/-
# Ideal signatures and an insecure wire build an authenticated channel, exactly

`authenticate_secure.statement`, in two parts.

**Availability** (`auth_available`): with nobody attacking, the real world (Alice signing, the wire
relayed in order, Bob verifying) is the channel delivering in order. A coupling on an invariant
(`couple_inv`): every pair on the wire is a valid signature whose hash is already in the table, and
Bob's inbox holds only pairs from the wire; so Bob's check always passes, and forgetting the keys,
the table and the signatures maps one world onto the other.

**Security** (`auth_secure`): two lazy-sampling hybrids, as AC_DSL's proof (`Authenticate.lean`
there): the real world judges a pair when Bob takes it and signs when Alice sends; the simulator
judges when Eve injects and signs when Eve reads. `MID` signs eagerly and judges early; the real
world is `MID` with the pending verdicts drawn (`κR`), the ideal world `MID` with the pending
signatures drawn (`κI`), each a coupling whose equations are lazy sampling commuting
(`Lazy.comm_lazy`).
-/
import ACSchnorr.Proofs.SigScheme
import ACSchnorr.Proofs.Lazy

open AcSpec ACLang ACStd ACClassical.KlPMF

noncomputable section

namespace ACSchnorr

model ACClassical.KlPMF

variable (F G M : Type) [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
  [DecidableEq M] (g : G)

/-! ## Availability -/

/-- The blocked real world's state: the relay's count, the wire, Bob's inbox, the keys, what was
signed, the table. -/
abbrev AvSt := ℕ × List (M × G × F) × List (M × G × F) × (G × F) × List M × Map (M × G) F × PUnit

/-- What availability keeps: the keys match, the wire carries what was signed, each pair on it
verifies against the table, and Bob's inbox holds only pairs from the wire. -/
def AvInv (v : AvSt F G M) : Prop :=
  v.2.2.2.1.1 = v.2.2.2.1.2 • g ∧ v.2.1.map Prod.fst = v.2.2.2.2.1 ∧
  (∀ p ∈ v.2.1, ∃ c, v.2.2.2.2.2.1 (p.1, p.2.1) = some c ∧ p.2.2 • g = p.2.1 + c • v.2.2.2.1.1) ∧
  ∀ p ∈ v.2.2.1, p ∈ v.2.1

omit [Fintype F] [DecidableEq G] [DecidableEq M] in
variable {F G M g} in
/-- Signing keeps the invariant: the table only grows, and the new pair verifies. -/
theorem avInv_send {n : ℕ} {w ib : List (M × G × F)} {k : G × F} {sg : List M} {t t' : Map (M × G) F}
    (h : AvInv F G M g (n, w, ib, k, sg, t, ())) (m : M) (R : G) (z c : F)
    (ht : ∀ e c, t e = some c → t' e = some c) (hc : t' (m, R) = some c) (hz : z • g = R + c • k.1) :
    AvInv F G M g (n, w ++ [(m, R, z)], ib, k, sg ++ [m], t', ()) := by
  obtain ⟨hk, hw, hv, hi⟩ := h
  refine ⟨hk, by simp [hw], fun p hp => ?_, fun p hp => List.mem_append_left _ (hi p hp)⟩
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨c', hc', e⟩ := hv p hp
    exact ⟨c', ht _ _ hc', e⟩
  · simp only [List.mem_singleton] at hp; subst hp
    exact ⟨c, hc, hz⟩

omit [Fintype F] [DecidableEq G] in
/-- A Schnorr signature verifies: `(r + c·sk)•g = r•g + c•pk`. -/
theorem sig_eq (pk : G) (r c sk : F) (hk : pk = sk • g) : (r + c * sk) • g = r • g + c • pk := by
  rw [add_smul, mul_smul, hk]

omit [Field F] [Fintype F] [AddCommGroup G] [Module F G] in
/-- Filling an empty entry keeps the others. -/
theorem insert_keep {t : Map (M × G) F} {d e : M × G} {c c' : F} (hd : t d = none) (he : t e = some c) :
    (Map.insert t d c') e = some c := by
  by_cases h : e = d
  · subst h; simp_all
  · simp [Map.insert, h, he]

/-- The blocked real world's state, as the channel's: what was signed, and Bob's inbox, its
signatures forgotten. -/
noncomputable def avκ (v : AvSt F G M) : PMF (ℕ × List M × List (Option M) × PUnit) :=
  PMF.pure (v.1, v.2.2.2.2.1, v.2.2.1.map (some ∘ Prod.fst), ())

/-- **Availability, as worlds**: with nobody attacking, the real world is the channel delivering in
order. -/
theorem auth_avail_world :
    (((SIG F G M g).pair (WIRE (C := ACClassical.KlPMF) (M × G × F))).comp ((authenticate F G M).parL _)).comp
      (AC.Converter.parR _ (((idle_sig F G M).par (relayWire (C := ACClassical.KlPMF) (M × G × F))).comp (authenticate_secure.zeta F G M)))
    ≈ (CHANNEL (C := ACClassical.KlPMF) M).comp (AC.Converter.parR _ (quietChannel (C := ACClassical.KlPMF) M)) := by
  couple_inv (avκ F G M) on (AvInv F G M g) from ((0, [], [], (0, 0), [], empty, ()) : AvSt F G M) [SIG, WIRE, CHANNEL, authenticate, authenticate_secure, idle_sig, relayWire, quietChannel] with n w ib k sg t
  · exact ⟨by simp, by simp, by simp, by simp⟩
  · -- the key pair is `(sk • g, sk)`
    rintro _ x hx rfl
    simp [keygen] at hx
    obtain ⟨_, rfl⟩ := hx
    simp
  · -- Send
    rintro ⟨hk, hw, hv, hi⟩
    fused_simp [sign, Eff.lazy, SIG.handler.eq_def, lazy_pure_monad]
    intro p hp
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, PMF.mem_support_uniformOfFintype,
      true_and] at hp
    obtain ⟨r, x, hx, rfl⟩ := hp
    split at hx <;> rename_i hc
    · fused_simp_at hx
      subst hx
      exact avInv_send ⟨hk, hw, hv, hi⟩ _ _ _ _ (fun _ _ h => h) hc (sig_eq _ _ g _ _ _ _ hk)
    · fused_simp_at hx
      obtain ⟨c, rfl⟩ := hx
      exact avInv_send ⟨hk, hw, hv, hi⟩ _ _ _ c (fun _ _ h => insert_keep F G M hc h)
        (by simp [Map.insert]) (sig_eq _ _ g _ _ _ _ hk)
  · -- Receive
    rintro ⟨hk, hw, hv, hi⟩
    rcases ib with _ | ⟨p, ib⟩
    · simpa using ⟨hk, hw, fun a b c h => hv _ h⟩
    · obtain ⟨m, R, z⟩ := p
      obtain ⟨c, hc, hz⟩ := hv _ (hi _ List.mem_cons_self)
      simp only at hc hz
      have hm : Contains.contains m sg = true := by
        simpa [Contains.contains, ← hw] using ⟨_, _, hi _ List.mem_cons_self⟩
      fused_simp [verify, Eff.lazy, SIG.handler.eq_def, lazy_pure_monad, hc, hz, hm]
      simpa using ⟨hk, hw, fun a b c h => hv _ h, fun a b c h => hi _ (List.mem_cons_of_mem _ h)⟩
  · -- Flush
    rintro ⟨hk, hw, hv, hi⟩
    cases hwn : List.at w n
    · fused_simp
      simpa using ⟨hk, hw, fun a b c h => hv _ h, fun a b c h => hi _ h⟩
    · rename_i p
      fused_simp [WIRE.handler.eq_def]
      have hp : p ∈ w := List.mem_of_getElem? hwn
      simpa using ⟨hk, hw, fun a b c h => hv _ h, fun a b c h => by
        rcases h with h | h
        exacts [hi _ h, h ▸ hp]⟩
  · simp [keygen]
  · -- Send: the draws are not seen
    intro _; exact PMF.bind_const _ _
  · -- Receive: a pair from the wire verifies, its message was signed
    rintro ⟨hk, hw, hv, hi⟩
    rcases ib with _ | ⟨⟨m, R, z⟩, ib⟩
    · fused_simp [CHANNEL.handler.eq_def, List.map_nil]
    · obtain ⟨c, hc, hz⟩ := hv _ (hi _ List.mem_cons_self)
      simp only at hc hz
      have hm : Contains.contains m sg = true := by
        simpa [Contains.contains, ← hw] using ⟨_, _, hi _ List.mem_cons_self⟩
      fused_simp [verify, Eff.lazy, SIG.handler.eq_def, lazy_pure_monad, hc, hz, hm,
        CHANNEL.handler.eq_def, decide_true, Bool.and_self, Bool.true_eq_false, List.map_cons]
  · -- Flush: the relay carries the next pair, the channel the next message
    rintro ⟨hk, rfl, hv, hi⟩
    cases hwn : List.at w n
    · fused_simp [List.getElem?_map, hwn]
    · fused_simp [List.getElem?_map, hwn, WIRE.handler.eq_def, CHANNEL.handler.eq_def,
        List.map_append, List.map_cons, List.map_nil]
/-! ## Security: the hybrid `MID` -/

-- The hybrid: as the real world, Alice's messages signed when sent; as the simulator, a pair judged
-- when Eve injects it; as the channel, Bob told a message only if it was sent.
resource MID where
  -- The hybrid: signing when Alice sends (as the real world), judging a pair when Eve injects it
  -- (as the simulator); Bob checks only that the message was sent (as the channel).
  interface A : Send M => Sent
  interface B : Receive => Got (Option M)
  interface E
    PublicKey             => Key G
    Hash (M × G)          => Value F
    Read                  => Wire (List (M × (G × F)))
    Inject (M × (G × F))  => Done
  state (pk, sk) : G × F <-$ keygen g
  state sent  : List M := []
  state wire  : List (M × (G × F)) := []
  state table : Map (M × G) F := empty
  state inbox : List (Option M) := []
  rule send:
    on A.Send m
    do s <- sign g pk sk m using table
       sent := sent push m
       wire := wire push (m, s)
       reply A.Sent
  rule receive:
    on B.Receive
    do when inbox is empty: reply B.Got none
       let x := inbox head
       inbox := inbox tail
       when x is none: reply B.Got none
       let m := x value
       when m not in sent: reply B.Got none
       reply B.Got (some m)
  rule key: on E.PublicKey do reply E.Key pk
  rule hash:
    on E.Hash x
    do when x not in table: table[x] <-$ uniform F
       reply E.Value table[x]
  rule read: on E.Read do reply E.Wire wire
  rule inject:
    on E.Inject (m, s)
    do ok <- verify g pk m s using table
       when ok:
         inbox := inbox push (some m)
         reply E.Done
       inbox := inbox push none
       reply E.Done

/-- `MID`'s ports, as the worlds': Alice's and Bob's as the channel's, Eve's as the signatures' and
the wire's. -/
def midR : AC.Relabel ((MID.H M).iface ⊕ᵢ (MID.E F G M).iface)
    ((CHANNEL.H M).iface ⊕ᵢ ((SIG.E F G M).iface ⊕ᵢ (WIRE.E (M × G × F)).iface)) where
  f
    | .inl (.inl .Send) => .inl (.inl .Send)
    | .inl (.inr .Receive) => .inl (.inr .Receive)
    | .inr (.inl .PublicKey) => .inr .PublicKey
    | .inr (.inl .Hash) => .inr .Hash
    | .inr (.inr .Read) => .inr .Read
    | .inr (.inr .Inject) => .inr .Inject
  hIn j := by split_port j <;> rfl
  hOut j := by split_port j <;> rfl

/-- The hybrid world. -/
abbrev MIDW := (MID F G M g).comp (AC.Converter.relay (midR F G M))

/-- The verdicts on pairs, judged in turn against the table. -/
def verdicts (pk : G) :
    List (M × (G × F)) → Eff (CIface.oracle (C := ACClassical.KlPMF) (M × G) F) (List (Option M))
  | [] => .pure []
  | p :: ps => verify g pk p.1 p.2 >>= fun ok => verdicts pk ps >>= fun vs =>
      .pure ((if ok then some p.1 else none) :: vs)

omit [Fintype F] [DecidableEq M] in
/-- A pair added last is judged last. -/
theorem verdicts_append (pk : G) (ps : List (M × (G × F))) (p : M × (G × F)) :
    verdicts F G M g pk (ps ++ [p]) = verdicts F G M g pk ps >>= fun vs => verify g pk p.1 p.2 >>= fun ok =>
      .pure (vs ++ [if ok then some p.1 else none]) := by
  induction ps with
  | nil => simp [verdicts]
  | cons p' ps ih => simp [verdicts, ih]

/-- The real world's state, as `MID`'s: the pairs waiting in Bob's inbox judged now. -/
def κR (v : List (M × G × F) × List (M × G × F) × (G × F) × List M × Map (M × G) F × PUnit) :
    PMF ((G × F) × List M × List (M × G × F) × Map (M × G) F × List (Option M) × PUnit) :=
  (Lazy.lrun (verdicts F G M g v.2.2.1.1 v.2.1) v.2.2.2.2.1).map fun x => (v.2.2.1, v.2.2.2.1, v.1, x.2, x.1, ())

/-- **The real world is `MID`**, the pending verdicts drawn: each step commutes with judging the
pairs waiting, by lazy sampling. -/
theorem real_mid :
    ((SIG F G M g).pair (WIRE (M × G × F))).comp ((authenticate F G M).parL _)
      ≈ MIDW F G M g := by
  couple (κR F G M g) [SIG, WIRE, authenticate, MID, midR] with w ib k sg t
  · simp [κR, verdicts, Lazy.lrun, PMF.map, Function.comp_def]
  · -- Send: signing and the pending verdicts commute
    rename_i q
    erw [toPMF_interp_empty]
    simp only [PMF.bind_map, Function.comp_def, Lazy.lrun]
    exact Lazy.comm_lazy_apply _ _ (fun s vs t' => ((), k, sg ++ [q], w ++ [(q, s)], t', vs, ())) t
  · -- Receive: Bob judges the pair he takes, `MID` judged it already
    rcases ib with _ | ⟨⟨m, R, z⟩, ib⟩
    · simp [Lazy.lrun, verdicts]
    · fused_simp [SIG.handler.eq_def, Lazy.lrun, verdicts, Lazy.lazy_bind]
      erw [toPMF_interp_empty]
      simp only [Lazy.lazy_map, toPMF_map, PMF.bind_map, Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun a => ?_)
      rcases a with ⟨ok, t1⟩
      cases ok <;> cases hm : Contains.contains m sg
      all_goals fused_simp [hm, Bool.false_and, Bool.and_true, Bool.true_and, Bool.and_false,
        Bool.true_eq_false]
  · -- Hash: a question and the pending verdicts commute
    rename_i x
    erw [toPMF_interp_empty]
    simp only [PMF.bind_map, Function.comp_def, Lazy.lrun]
    refine (?_ : _ = (toPMF ((Eff.query (I := CIface.oracle (C := ACClassical.KlPMF) (M × G) F) () x).lazy
        (I := CIface.empty) t)).bind fun y => (toPMF ((verdicts F G M g k.1 ib).lazy y.2)).bind fun z =>
          PMF.pure (y.1, k, sg, w, z.2, z.1, ())).trans
      ((Lazy.comm_lazy_apply _ _ (fun c vs t' => (c, k, sg, w, t', vs, ())) t).trans ?_)
    · split <;> rename_i h
      · simp [Eff.query, Eff.lazy, h, map_insert_self _ _ _ h]
      · simp [Eff.query, Eff.lazy, h, PMF.map, Function.comp_def]
    · refine congrArg (PMF.bind _) (funext fun a => ?_)
      split <;> rename_i h
      · simp [Eff.query, Eff.lazy, h, map_insert_self _ _ _ h]
      · simp [Eff.query, Eff.lazy, h, PMF.map, Function.comp_def]
  · -- Inject: the new pair is judged last, in either world
    simp only [Lazy.lrun, verdicts_append, Lazy.lazy_bind, toPMF_bind, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun b => ?_))
    split <;> simp [*, Eff.lazy]

/-- Signing messages in turn, against the table. -/
def signs (pk : G) (sk : F) : List M → Eff (CIface.oracle (C := ACClassical.KlPMF) (M × G) F) (List (M × (G × F)))
  | [] => .pure []
  | m :: ms => sign g pk sk m >>= fun s => signs pk sk ms >>= fun r => .pure ((m, s) :: r)

/-- The simulator's loop at `Read` signs the messages in turn: it is `signs`, appended. -/
theorem forIn_signs {I : CIface ACClassical.KlPMF} (pk : G) (sk : F) (ms : List M)
    (sh : List (M × G × F)) (t : Map (M × G) F) :
    forIn (m := Eff I) ms (sh, t) (fun m s =>
      (fun a => ForInStep.yield (s.1 ++ [(m, a.1)], a.2)) <$> (sign g pk sk m).lazy (I := I) s.2) =
      (fun x => (sh ++ x.1, x.2)) <$> (signs F G M g pk sk ms).lazy (I := I) t := by
  induction ms generalizing sh t with
  | nil => simp [signs]
  | cons m ms ih =>
    simp only [List.forIn_cons, signs, Lazy.lazy_bind, map_bind, bind_map_left, ih]
    congr 1; funext x
    simp [List.append_assoc]

/-- Signing returns one signature per message. -/
theorem signs_length (pk : G) (sk : F) (ms : List M) (t : Map (M × G) F)
    (x : List (M × G × F) × Map (M × G) F)
    (hx : x ∈ (toPMF ((signs F G M g pk sk ms).lazy (I := CIface.empty) t)).support) :
    x.1.length = ms.length := by
  induction ms generalizing t x with
  | nil => simp [signs] at hx; simp [hx]
  | cons m ms ih =>
    simp only [signs, Lazy.lazy_bind, toPMF_bind, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, -, z, hz, hx⟩ := hx
    simp [Eff.lazy] at hx
    subst hx
    simp [ih _ _ hz]

omit [DecidableEq G] [DecidableEq M] in
/-- A message added last is signed last. -/
theorem signs_append (pk : G) (sk : F) (ms : List M) (m : M) :
    signs F G M g pk sk (ms ++ [m]) = signs F G M g pk sk ms >>= fun r => sign g pk sk m >>= fun s =>
      .pure (r ++ [(m, s)]) := by
  induction ms with
  | nil => simp [signs]
  | cons m' ms ih => simp [signs, ih]

/-- The ideal world's state: the simulator's keys, what it showed, its table; the channel's sent
messages and inbox. -/
abbrev IdSt := (G × F) × List (M × G × F) × Map (M × G) F × List M × List (Option M) × PUnit

/-- The simulator never shows more than was sent. -/
def InvI (v : IdSt F G M) : Prop := v.2.1.length ≤ v.2.2.2.1.length

/-- The ideal world's state, as `MID`'s: what was sent and not yet shown, signed now. -/
def κI (v : IdSt F G M) :
    PMF ((G × F) × List M × List (M × G × F) × Map (M × G) F × List (Option M) × PUnit) :=
  (Lazy.lrun (signs F G M g v.1.1 v.1.2 (v.2.2.2.1.drop v.2.1.length)) v.2.2.1).map fun x =>
    (v.1, v.2.2.2.1, v.2.1 ++ x.1, x.2, v.2.2.2.2.1, ())

/-- **The ideal world is `MID`**, the pending signatures drawn: each step commutes with signing what
was sent and not shown, by lazy sampling; `InvI` keeps the messages to sign at the end. -/
theorem ideal_mid :
    (CHANNEL M).comp (AC.Converter.parR _ ((authenticate_secure.sim F G M g).comp
      (AC.Converter.relay ((SIG.E F G M).sumRelabel (WIRE.E (M × G × F))))))
      ≈ MIDW F G M g := by
  couple_inv (κI F G M g) on (InvI F G M) from (((0, 0), [], empty, [], [], ()) : IdSt F G M)
    [CHANNEL, authenticate_secure, MID, midR] with k sh t sn ib
  · simp [InvI]
  · intros; simp_all
  · -- Send
    intro h p hp; simp at hp; subst hp; simp; omega
  · -- Receive
    intro h p hp
    rcases ib with _ | ⟨_ | m, ib⟩
    · simp at hp; subst hp; simpa using h
    · simp at hp; subst hp; simpa using h
    · simp only at hp
      split at hp <;> (simp at hp; subst hp; simpa using h)
  · -- PublicKey
    intro h p hp; simp at hp; subst hp; simpa using h
  · -- Hash
    intro h p hp
    split at hp
    · fused_simp_at hp; subst hp; simpa using h
    · fused_simp_at hp; obtain ⟨c, rfl⟩ := hp; simpa using h
  · -- Read: everything sent is shown
    intro h p hp
    rw [forIn_signs] at hp
    fused_simp_at hp
    rw [toPMF_interp_lazy] at hp
    simp only [PMF.support_map, Set.mem_image] at hp
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hp
    have := signs_length F G M g _ _ _ _ x hx
    simp [this]; omega
  · -- Inject
    intro h p hp
    fused_simp_at hp [Eff.interp_bind]
    obtain ⟨a, ha, a1, ha1, rfl⟩ := hp
    rw [toPMF_interp_lazy, PMF.support_map] at ha
    obtain ⟨a, -, rfl⟩ := ha
    split at ha1 <;> fused_simp_at ha1 [CHANNEL.handler.eq_def] <;> (subst ha1; simpa using h)
  · simp [signs, Lazy.lrun]
  · -- Send: the new message is signed last, in either world
    rename_i q; intro h
    rw [List.drop_append_of_le_length h, signs_append]
    simp only [Lazy.lrun, Lazy.lazy_bind, toPMF_bind, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun b => ?_))
    simp [Eff.lazy, List.append_assoc]
  · -- Receive: the channel's code in both, the signatures untouched
    intro h
    rcases ib with _ | ⟨_ | m, ib⟩
    · simp
    · simp
    · cases hm : Contains.contains m sn <;> simp [hm]
  · intro _; trivial
  · -- Hash: a question and the pending signatures commute
    rename_i x; intro h
    refine (?_ : _ = (toPMF ((Eff.query (I := CIface.oracle (C := ACClassical.KlPMF) (M × G) F) () x).lazy
        (I := CIface.empty) t)).bind fun y => (toPMF ((signs F G M g k.1 k.2 (sn.drop sh.length)).lazy y.2)).bind
          fun z => PMF.pure (y.1, k, sn, sh ++ z.1, z.2, ib, ())).trans
      ((Lazy.comm_lazy_apply _ _ (fun c sg t' => (c, k, sn, sh ++ sg, t', ib, ())) t).trans ?_)
    · split <;> rename_i hh
      · fused_simp [Eff.query, Eff.lazy, hh, map_insert_self _ _ _ hh, Lazy.lrun]
      · fused_simp [Eff.query, Eff.lazy, hh, Lazy.lrun]
    · simp only [Lazy.lrun]
      refine congrArg (PMF.bind _) (funext fun a => ?_)
      split <;> rename_i hh
      · simp [Eff.query, Eff.lazy, hh, map_insert_self _ _ _ hh]
      · simp [Eff.query, Eff.lazy, hh, PMF.map, Function.comp_def]
  · -- Read: the simulator signs now what `MID` signed already
    intro h
    rw [forIn_signs]
    simp only [Eff.interp_map, toPMF_map]
    rw [toPMF_interp_lazy]
    simp only [Lazy.lrun, PMF.map_comp, PMF.bind_map, Function.comp_def]
    refine PMF.bind_congr_support fun x hx => ?_
    have hl := signs_length F G M g _ _ _ _ x hx
    have hd : sn.drop (sh.length + x.1.length) = [] := List.drop_eq_nil_of_le (by simp [hl]; omega)
    simp [hd, signs]
  · -- Inject: judging and the pending signatures commute
    rename_i q; intro h
    simp only [Eff.interp_bind, toPMF_bind]
    rw [toPMF_interp_lazy]
    simp only [PMF.bind_map, PMF.bind_bind, Function.comp_def, Lazy.lrun]
    refine (?_ : _ = (toPMF ((verify g k.1 q.1 q.2).lazy (I := CIface.empty) t)).bind fun v =>
        (toPMF ((signs F G M g k.1 k.2 (sn.drop sh.length)).lazy v.2)).bind fun z =>
          PMF.pure ((), k, sn, sh ++ z.1, z.2, ib ++ [if v.1 then some q.1 else none], ())).trans
      ((Lazy.comm_lazy_apply (verify g k.1 q.1 q.2) (signs F G M g k.1 k.2 (sn.drop sh.length))
        (fun ok sg t' => ((), k, sn, sh ++ sg, t', ib ++ [if ok then some q.1 else none], ())) t).trans ?_)
    · refine congrArg (PMF.bind _) (funext fun v => ?_)
      rcases v with ⟨ok, t1⟩
      cases ok <;> fused_simp [CHANNEL.handler.eq_def]
    · refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun b => ?_))
      split <;> simp [*]

/-! ## The claim -/

/-- **Ideal signatures and an insecure wire build an authenticated channel, exactly.** -/
theorem authenticate_holds : authenticate_secure.statement F G M g := by
  unfold authenticate_secure.statement
  refine ⟨fun D _ => ?_, AC.secure_of_equiv _ ((ideal_mid F G M g).trans (real_mid F G M g).symm)⟩
  rw [AC.dist, AC.resource_equiv_iff.1 (auth_avail_world F G M g) D, sub_self, abs_zero]

/-- info: 'ACSchnorr.authenticate_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms authenticate_holds

/-- **The channel, proved**: Schnorr's scheme builds ideal signatures (up to `euf`), and they and
the wire build the channel (exactly). -/
theorem sign_then_verify_holds [DecidableEq F] : sign_then_verify_secure.statement F G M g :=
  sign_then_verify_secure.proof F G M g (sig_scheme_holds F G M g) (authenticate_holds F G M g)

end ACSchnorr
