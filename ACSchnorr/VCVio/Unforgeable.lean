/-
# Telling `SIGREAL` from `SIGIDEAL` is forging Schnorr

The discharge of `assumption euf`, ported from AC_DSL (`AcDsl/Examples/Proofs/Unforgeable.lean`):
whatever tells the games apart, written as a VCVio program, yields a forger winning VCVio's EUF-CMA
experiment for Schnorr (`Schnorr.signature`, in `FiatShamir.runtime`) at least as often.

1. **The games, written in VCVio** (`flagged`): the specification's `SIGREAL` and `SIGIDEAL` are,
   in distribution, two flagged games over VCVio's random-oracle table that differ only on a valid
   pair on an unsigned message (`real_equiv`, `ideal_equiv`).
2. **Identical until bad**: telling them apart costs at most raising the flag, in the world where
   signing stops once it is up (`adv_le_flag₂`).
3. **A raised flag is a win**: in that world the flag records a forgery the table keeps valid, and
   the world *is* VCVio's experiment run on an explicit forger (`forger`).
-/
import ACSchnorr.Specs
import ACSchnorr.VCVio.RandomOracle
import Examples.Schnorr.Signature

open OracleSpec OracleComp ACClassical.VCVio ACSchnorr.ROM ACLang

noncomputable section

namespace ACSchnorr.EUF

set_option linter.deprecated false

variable {F G M : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
  [DecidableEq G] [DecidableEq M]

/-- The games' interface: `SIGREAL`'s faces. -/
abbrev GI (F G M : Type) [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    [DecidableEq M] : AC.Interface ACClassical.KlPMF :=
  (SIGREAL.H F G M).iface ⊕ᵢ SIGREAL.E.iface

/-- The flagged games' memory: the key pair, what was signed, the first forgery seen, the table. -/
abbrev FState (F G M : Type) := (G × F) × List M × Option (M × (G × F)) × ROCache (M × G) F

/-- Verification, as a hash-only program. -/
def vf (g : G) (pk : G) (m : M) (s : G × F) : OracleComp (M × G →ₒ F) Bool := do
  let c ← liftM ((M × G →ₒ F).query (m, s.1))
  pure (decide (s.2 • g = s.1 + c • pk))

variable [SampleableType F] (g : G)

/-- VCVio's Schnorr. -/
abbrev sig (F G M : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F] [AddCommGroup G]
    [Module F G] [DecidableEq G] [DecidableEq M] [SampleableType G] (g : G) :=
  Schnorr.signature F G g M

variable [SampleableType G]

/-- **The flagged games.** The flag goes up on the first valid pair whose message was not signed,
and the pair is recorded. `ideal` decides validity as `SIGIDEAL` does; `stop` makes signing do
nothing once the flag is up. -/
def flagged (ideal stop : Bool) :
    QueryImpl (qspec (GI F G M)) (StateT (FState F G M × Bool) ProbComp)
  | ⟨.inl .PublicKey, _⟩ => do let st ← get; pure st.1.1.1
  | ⟨.inl .Sign, m⟩ => StateT.mk fun st =>
      if stop && st.2 then pure (((0 : G), (0 : F)), st) else do
        let p ← (runRO ((sig F G M g).sign st.1.1.1 st.1.1.2 m)).run st.1.2.2.2
        pure (p.1, ((st.1.1, st.1.2.1 ++ [m], st.1.2.2.1, p.2), st.2))
  | ⟨.inl .Valid, (m, s)⟩ => StateT.mk fun st => do
      let p ← (runVf (vf g st.1.1.1 m s)).run st.1.2.2.2
      pure (if ideal then p.1 && decide (m ∈ st.1.2.1) else p.1,
        ((st.1.1, st.1.2.1,
          if !st.2 && p.1 && !decide (m ∈ st.1.2.1) then some (m, s) else st.1.2.2.1, p.2),
          st.2 || (!st.2 && p.1 && !decide (m ∈ st.1.2.1))))
  | ⟨.inl .Hash, x⟩ => StateT.mk fun st => do
      let p ← (roQuery (D := M × G) (R := F) x).run st.1.2.2.2
      pure (p.1, ((st.1.1, st.1.2.1, st.1.2.2.1, p.2), st.2))
  | ⟨.inr e, _⟩ => nomatch e


/-- Key generation, as a coin program. -/
abbrev kg : ProbComp (G × F) := (DiffieHellman.dlogGenerable (F := F) g).gen

/-- The flagged games start with fresh keys, nothing signed, no forgery, an empty table. -/
def flagInit : ProbComp (FState F G M) := do
  let k ← kg g
  pure (k, [], none, ∅)

/-- A flagged game. -/
abbrev V (ideal stop : Bool) : Game (qspec (GI F G M)) :=
  ⟨FState F G M × Bool, (·, false) <$> flagInit g, flagged g ideal stop⟩

/-- The flag never goes down. -/
theorem flagged_mono (ideal stop : Bool) (t : (qspec (GI F G M)).Domain)
    (p : FState F G M × Bool) (hp : p.2 = true) :
    ∀ z ∈ support ((flagged g ideal stop t).run p), z.2.2 = true := by
  obtain ⟨⟨k, log, rec, c⟩, b⟩ := p
  simp only at hp
  subst hp
  rcases t with ⟨(_ | _ | _ | _) | e, q⟩
  · simp [flagged]
  · cases stop <;> simp [flagged]
  · obtain ⟨m, s⟩ := q
    simp [flagged]
  · simp [flagged]
  · exact nomatch e

/-- The real and the ideal game agree on every step that leaves the flag down. -/
theorem agree_real_ideal (t : (qspec (GI F G M)).Domain) (st : FState F G M)
    (u : (qspec (GI F G M)).Range t) (st' : FState F G M) :
    Pr[= (u, (st', false)) | (flagged g false false t).run (st, false)] =
      Pr[= (u, (st', false)) | (flagged g true false t).run (st, false)] := by
  obtain ⟨k, log, rec, c⟩ := st
  rcases t with ⟨(_ | _ | _ | _) | e, q⟩
  · rfl
  · rfl
  · obtain ⟨m, s⟩ := q
    simp only [flagged, StateT.run_mk]
    refine probOutput_bind_congr fun p _ => ?_
    by_cases hv : p.1 = true <;> by_cases hm : m ∈ log <;> simp [hv, hm]
    rw [(probOutput_eq_zero_iff _ _).2 (by simp), (probOutput_eq_zero_iff _ _).2 (by simp)]
  · rfl
  · exact nomatch e

/-- The real game and the forger world agree on every step that starts with the flag down. -/
theorem agree_real_stop (t : (qspec (GI F G M)).Domain) (st : FState F G M)
    (u : (qspec (GI F G M)).Range t) (st' : FState F G M) :
    Pr[= (u, (st', false)) | (flagged g false false t).run (st, false)] =
      Pr[= (u, (st', false)) | (flagged g false true t).run (st, false)] := by
  rcases t with ⟨(_ | _ | _ | _) | e, q⟩ <;> rfl

/-- **Hops 1 and 2, on the flagged games.** Telling the real from the ideal game costs at most the
probability that the forger world raises its flag. -/
theorem adv_le_flag₂ (D : Dist (qspec (GI F G M))) :
    adv D (V g false false) (V g true false) ≤
      (𝒟[(fun z : Bool × FState F G M × Bool => z.2.2) <$>
        (flagInit (F := F) (M := M) g >>= fun s =>
          StateT.run (simulateQ (coins (FState F G M × Bool) + flagged (F := F) (M := M) g false true) D)
            (s, false))] {true}).toReal := by
  refine (adv_le_flag (flagInit g) _ _ (agree_real_ideal g) (flagged_mono g _ false)
    (flagged_mono g _ false) D).trans (le_of_eq ?_)
  rw [flag_evalDist_eq (flagInit g) _ _ (agree_real_stop g) (flagged_mono g _ false)
    (flagged_mono g _ true) D]


/-! ## Hop 3: a raised flag is a win -/

/-- Once the flag is up, a pair is on record whose message was never signed and whose
verification the table has fixed to `true`. -/
def FlagOk (st : FState F G M × Bool) : Prop :=
  st.2 = true → ∃ m s, st.1.2.2.1 = some (m, s) ∧ m ∉ st.1.2.1 ∧
    ROCache.Fixes st.1.2.2.2 (vf g st.1.1.1 m s) true

/-- The forger world's handler: the real flagged game that stops signing once the flag is up. -/
abbrev forgerWorld :
    QueryImpl (unifSpec + qspec (GI F G M)) (StateT (FState F G M × Bool) ProbComp) :=
  coins (FState F G M × Bool) + flagged (F := F) (M := M) g false true

theorem flagOk_step (t : (unifSpec + qspec (GI F G M)).Domain) (st : FState F G M × Bool)
    (h : FlagOk g st) :
    ∀ y ∈ support ((forgerWorld (F := F) (M := M) g t).run st), FlagOk g y.2 := by
  obtain ⟨⟨k, log, rec, c⟩, b⟩ := st
  rcases t with t | ⟨(_ | _ | _ | _) | e, q⟩
  · simp [coins, StateT.run_lift]; exact h
  · simp [flagged]; exact h
  · cases b
    · simp [flagged, FlagOk]
    · simp [flagged]; exact h
  · obtain ⟨m, s⟩ := q
    intro y hy
    simp only [QueryImpl.add_apply_inr, flagged, StateT.run_mk, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    have hext := runVf_ext _ c p hp
    cases b
    · by_cases hv : p.1 = true <;> by_cases hm : m ∈ log
      · simp [FlagOk, hv, hm]
      · intro _
        refine ⟨m, s, by simp [hv, hm], hm, ?_⟩
        simpa [hv] using runVf_fixes _ c p hp
      · simp [FlagOk, hv, hm]
      · simp [FlagOk, hv, hm]
    · obtain ⟨m', s', hr, hm', hf⟩ := h rfl
      intro _
      exact ⟨m', s', by simpa using hr, hm', hf.mono hext⟩
  · intro y hy
    simp only [QueryImpl.add_apply_inr, flagged, StateT.run_mk, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    have hext := roQuery_ext _ c p hp
    intro hb
    obtain ⟨m', s', hr, hm', hf⟩ := h hb
    exact ⟨m', s', hr, hm', hf.mono hext⟩
  · exact nomatch e

variable [Inhabited M]

/-- The closing verification of the EUF-CMA experiment, from a forger-world memory: the recorded
pair (or a default one) is re-verified against the final table, and its message must not have
been signed. -/
def check (z : Bool × FState F G M × Bool) : ProbComp Bool :=
  let p := z.2.1.2.2.1.getD (default, ((0 : G), (0 : F)))
  (fun v => !decide (p.1 ∈ z.2.1.2.1) && v.1) <$> (runVf (vf g z.2.1.1.1 p.1 p.2)).run z.2.1.2.2.2

theorem flag_le_check (D : Dist (qspec (GI F G M))) :
    𝒟[(fun z : Bool × FState F G M × Bool => z.2.2) <$>
        (flagInit (F := F) (M := M) g >>= fun s => (simulateQ (forgerWorld (F := F) (M := M) g) D).run (s, false))]
        {true} ≤
      𝒟[(flagInit (F := F) (M := M) g >>= fun s => (simulateQ (forgerWorld (F := F) (M := M) g) D).run (s, false))
        >>= check g] {true} := by
  rw [evalDist_apply_singleton, evalDist_apply_singleton, map_eq_bind_pure_comp]
  refine probOutput_bind_mono fun z hz => ?_
  simp only [mem_support_bind_iff] at hz
  obtain ⟨s₀, -, hz⟩ := hz
  have hinit : FlagOk g (s₀, false) := by simp [FlagOk]
  have hok := OracleComp.simulateQ_run_preserves_inv_of_query (forgerWorld (F := F) (M := M) g)
    (FlagOk g) (flagOk_step g) D (s₀, false) hinit z hz
  rcases hflag : z.2.2 with _ | _
  · simp [hflag]
  · obtain ⟨m, s, hr, hm, hf⟩ := hok hflag
    simp [hflag, check, hr, hm, hf _ (ROCache.Ext.refl _)]


/-! ## The forger -/

/-- What a forger may ask: coins and the hash, and the signing oracle. -/
abbrev AdvSpec (F G M : Type) := (unifSpec + (M × G →ₒ F)) + (M →ₒ (G × F))

/-- The forger's hash queries, to the experiment's random oracle. -/
abbrev advHash : QueryImpl (M × G →ₒ F) (OracleComp (AdvSpec F G M)) :=
  fun t => liftM ((AdvSpec F G M).query (.inl (.inr t)))

/-- The forger's memory: what it had signed, the first forgery it saw, and the flag. -/
abbrev ForgerState (F G M : Type) := (List M × Option (M × (G × F))) × Bool

/-- The forger plays the game for the distinguisher: it forwards coins and hash queries to the
experiment, has the public key, gets signatures from the signing oracle — and stops asking for
them once it has a forgery — verifies through the random oracle, and records the first valid pair
on a message it did not have signed. -/
def forgerH (pk : G) : QueryImpl (unifSpec + qspec (GI F G M))
    (StateT (ForgerState F G M) (OracleComp (AdvSpec F G M)))
  | .inl t => StateT.lift (liftM ((AdvSpec F G M).query (.inl (.inl t))))
  | .inr ⟨.inl .PublicKey, _⟩ => pure pk
  | .inr ⟨.inl .Sign, m⟩ => do
      let st ← get
      if st.2 then pure ((0 : G), (0 : F)) else do
        let s ← StateT.lift (liftM ((AdvSpec F G M).query (.inr m)))
        set ((st.1.1 ++ [m], st.1.2), st.2)
        pure s
  | .inr ⟨.inl .Valid, (m, s)⟩ => do
      let st ← get
      let v ← StateT.lift (simulateQ (advHash (F := F) (G := G) (M := M)) (vf g pk m s))
      set (if !st.2 && v && !decide (m ∈ st.1.1) then ((st.1.1, some (m, s)), true) else st)
      pure v
  | .inr ⟨.inl .Hash, x⟩ => StateT.lift (liftM ((AdvSpec F G M).query (.inl (.inr x))))
  | .inr ⟨.inr e, _⟩ => nomatch e

/-- **The forger** built from a distinguisher of `SIGREAL` and `SIGIDEAL`. -/
def forger (D : Dist (qspec (GI F G M))) : SignatureAlg.unforgeableAdv (sig F G M g) where
  main pk := do
    let z ← (simulateQ (forgerH g pk) D).run (([], none), false)
    pure (z.2.1.2.getD (default, ((0 : G), (0 : F))))


/-! ## The experiment, run on the forger -/

/-- The experiment's oracles for a fixed key pair, as one handler: coins and hash queries against
the table, signing logged — the log kept as the list of signed messages. -/
abbrev expImpl (k : G × F) :
    QueryImpl (AdvSpec F G M) (StateT (List M) (StateT (ROCache (M × G) F) ProbComp)) :=
  (roImpl (M × G) F).mapStateTBase
    ((HasQuery.toQueryImpl (spec := unifSpec + (M × G →ₒ F))
        (m := OracleComp (unifSpec + (M × G →ₒ F)))).liftTarget
      (StateT (List M) (OracleComp (unifSpec + (M × G →ₒ F)))) +
      QueryImpl.appendInputLog (loggedSpec := M →ₒ (G × F)) (fun m => (sig F G M g).sign k.1 k.2 m))

omit [Inhabited M] in
/-- The forger's hash queries reach the table, and nothing else. -/
theorem expImpl_advHash (k : G × F) {α : Type} (q : OracleComp (M × G →ₒ F) α) (log : List M)
    (c : ROCache (M × G) F) :
    ((simulateQ (expImpl g k) (simulateQ (advHash (F := F) (G := G) (M := M)) q)).run log).run c =
      (fun p => ((p.1, log), p.2)) <$> (runVf q).run c := by
  induction q using OracleComp.inductionOn generalizing c with
  | pure a => simp
  | query_bind t k' ih =>
    simp [ih, map_bind, QueryImpl.mapStateTBase]

/-- The forger running against the experiment's oracles, as one handler. -/
abbrev forgerRun (k : G × F) : QueryImpl (unifSpec + qspec (GI F G M))
    (StateT ((ForgerState F G M × List M) × ROCache (M × G) F) ProbComp) :=
  ((expImpl g k).mapStateTBase (forgerH g k.1)).flattenStateT.flattenStateT

/-- The forger world's memory, read as the forger's against the experiment. -/
def projF (st : FState F G M × Bool) : (ForgerState F G M × List M) × ROCache (M × G) F :=
  ((((st.1.2.1, st.1.2.2.1), st.2), st.1.2.1), st.1.2.2.2)

omit [Inhabited M] in
theorem forger_step (k : G × F) (t : (unifSpec + qspec (GI F G M)).Domain)
    (st : FState F G M × Bool) (hk : st.1.1 = k) :
    Prod.map id projF <$> ((forgerWorld (F := F) (M := M) g) t).run st =
      ((forgerRun g k) t).run (projF st) := by
  obtain ⟨⟨k', log, rec, c⟩, b⟩ := st
  simp only at hk
  subst hk
  rcases t with t | ⟨(_ | _ | _ | _) | e, q⟩
  · simp [projF, coins, QueryImpl.flattenStateT, QueryImpl.mapStateTBase, StateT.run_lift, forgerH,
      unifFwdImpl]
  · simp [projF, QueryImpl.flattenStateT, QueryImpl.mapStateTBase, flagged, forgerH]
  · cases b
    · simp [projF, QueryImpl.flattenStateT, QueryImpl.mapStateTBase, StateT.run_lift, flagged,
        forgerH]
    · simp [projF, QueryImpl.flattenStateT, QueryImpl.mapStateTBase, flagged, forgerH]
  · obtain ⟨m, s⟩ := q
    simp [projF, QueryImpl.flattenStateT, QueryImpl.mapStateTBase, StateT.run_lift, flagged,
      forgerH]
    rw [expImpl_advHash]
    simp only [Functor.map_map]
    congr 1
    funext a
    by_cases hb : b = true <;> by_cases hv : a.1 = true <;> by_cases hm : m ∈ log <;>
      simp [hb, hv, hm]
  · simp [projF, QueryImpl.flattenStateT, QueryImpl.mapStateTBase, StateT.run_lift, flagged,
      forgerH]
  · exact nomatch e


omit [Inhabited M] in
theorem forger_keys (k : G × F) (t : (unifSpec + qspec (GI F G M)).Domain)
    (st : FState F G M × Bool) (hk : st.1.1 = k) :
    ∀ y ∈ support (((forgerWorld (F := F) (M := M) g) t).run st), y.2.1.1 = k := by
  obtain ⟨⟨k', log, rec, c⟩, b⟩ := st
  simp only at hk
  subst hk
  rcases t with t | ⟨(_ | _ | _ | _) | e, q⟩
  · simp [coins, StateT.run_lift]
  · simp [flagged]
  · cases b
    · simp [flagged]; aesop
    · simp [flagged]
  · obtain ⟨m, s⟩ := q
    simp [flagged]; aesop
  · simp [flagged]; aesop
  · exact nomatch e

omit [Inhabited M] in
/-- For a fixed key pair, the forger world *is* the forger running against the experiment's
oracles, with the signing log as the list of what was signed, and the same table. -/
theorem forgerWorld_eq (k : G × F) (D : Dist (qspec (GI F G M))) :
    Prod.map id projF <$> (simulateQ (forgerWorld (F := F) (M := M) g) D).run ((k, [], none, ∅), false) =
      (simulateQ (forgerRun g k) D).run (((([], none), false), []), ∅) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv' _ _ (fun st => st.1.1 = k) projF
    (forger_keys g k) (forger_step g k) D _ rfl


omit [Inhabited M] in
/-- Schnorr's key generation, run against the table, draws the keys and leaves the table. -/
theorem runRO_keygen (c : ROCache (M × G) F) :
    (runRO (sig F G M g).keygen).run c = (fun k => (k, c)) <$> kg g := by
  simp only [runRO, sig, Schnorr.signature, FiatShamir, roImpl]
  exact roSim.run_liftM _ _ c

omit [Inhabited M] in
/-- Schnorr's verification, run against the table, is `vf`. -/
theorem runRO_verify (pk : G) (m : M) (s : G × F) (c : ROCache (M × G) F) :
    (runRO ((sig F G M g).verify pk m s)).run c = (runVf (vf g pk m s)).run c := by
  simp [runRO, runVf, sig, Schnorr.signature, FiatShamir, roImpl, vf, Schnorr.sigma]


omit [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G] [SampleableType G]
  [Inhabited M] in
/-- The random-oracle runtime is the table, run from empty. (The runtime decides equality of hash
points classically; any two deciders agree.) -/
theorem runtime_evalDist {α : Type} [MeasurableSpace α]
    (oa : OracleComp (unifSpec + (M × G →ₒ F)) α) :
    (FiatShamir.runtime (Commit := G) (Chal := F) M).evalDist oa = 𝒟[(runRO oa).run' ∅] := by
  rw [FiatShamir.runtime_eq_runtimeWithCache_empty, FiatShamir.runtimeWithCache_evalDist]
  congr
  exact Subsingleton.elim _ _

/-- **Hop 3, second half.** VCVio's EUF-CMA experiment for Schnorr, in the random-oracle runtime,
run on the forger, *is* the forger world followed by the experiment's closing verification. -/
theorem unforgeableExp_forger (D : Dist (qspec (GI F G M))) :
    SignatureAlg.unforgeableExp (FiatShamir.runtime (Commit := G) (Chal := F) M) (forger g D) =
      𝒟[(flagInit (F := F) (M := M) g >>= fun s =>
          (simulateQ (forgerWorld (F := F) (M := M) g) D).run (s, false)) >>= check g] := by
  unfold SignatureAlg.unforgeableExp
  rw [runtime_evalDist]
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, runRO_keygen, bind_map_left,
    map_bind, flagInit, bind_assoc, pure_bind]
  refine evalDist_bind_congr _ _ _ fun k => ?_
  -- the closing verification, read off the forger's view
  let fin : Bool × (ForgerState F G M × List M) × ROCache (M × G) F → ProbComp Bool := fun z =>
    let p := z.2.1.1.1.2.getD (default, ((0 : G), (0 : F)))
    (fun v => !decide (p.1 ∈ z.2.1.2) && v.1) <$> (runVf (vf g k.1 p.1 p.2)).run z.2.2
  have hR : (simulateQ (forgerWorld (F := F) (M := M) g) D).run ((k, [], none, ∅), false) >>=
        check g =
      (simulateQ (forgerRun g k) D).run (((([], none), false), []), ∅) >>= fin := by
    rw [← forgerWorld_eq, bind_map_left]
    refine OracleComp.bind_congr_of_forall_mem_support _ fun z hz => ?_
    have hk := OracleComp.simulateQ_run_preserves_inv_of_query (forgerWorld (F := F) (M := M) g)
      (fun st => st.1.1 = k) (forger_keys g k) D _ rfl z hz
    obtain ⟨b, ⟨k', log, rec, c⟩, fl⟩ := z
    simp only at hk
    subst hk
    rfl
  rw [hR]
  have key := QueryImpl.map_run_withLogging_inputs_eq_run_appendInputLog
    (spec₀ := unifSpec + (M × G →ₒ F)) (fun m => (sig F G M g).sign k.1 k.2 m)
    ((forger g D).main k.1) []
  simp only [List.nil_append] at key
  let Gk : ((M × (G × F)) × List M) → ROCache (M × G) F → ProbComp Bool := fun z c =>
    (fun v => !decide (z.1.1 ∈ z.2) && v.1) <$> (runVf (vf g k.1 z.1.1 z.1.2)).run c
  have hL : ∀ (W : OracleComp (unifSpec + (M × G →ₒ F))
        ((M × (G × F)) × (M →ₒ (G × F)).QueryLog))
      (f : ((M × (G × F)) × (M →ₒ (G × F)).QueryLog) × ROCache (M × G) F → ProbComp Bool),
      (∀ a, 𝒟[f a] = 𝒟[Gk (a.1.1, a.1.2.map (fun e => e.1)) a.2]) →
      𝒟[(simulateQ (roImpl (M × G) F) W).run ∅ >>= f] =
        𝒟[(simulateQ (roImpl (M × G) F) ((fun z => (z.1, z.2.map (fun e => e.1))) <$> W)).run ∅
          >>= fun a => Gk a.1 a.2] := by
    intro W f hf
    simp only [simulateQ_map, StateT.run_map, bind_map_left]
    exact evalDist_bind_congr _ _ _ hf
  refine (hL _ _ fun a => ?_).trans ?_
  · have hv := runRO_verify g k.1 a.1.1.1 a.1.1.2 a.2
    simp only [runRO] at hv
    simp only [simulateQ_pure, StateT.run_pure, hv, Gk, map_eq_bind_pure_comp,
      Function.comp_def, QueryLog.wasQueried_eq_decide_mem_map_fst, pure_bind]
    congr!
  simp only [SignatureAlg.signingOracle]
  rw [key, QueryImpl.simulateQ_mapStateTBase_run]
  simp only [forger, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc,
    pure_bind]
  rw [QueryImpl.simulateQ_mapStateTBase_run]
  simp only [forgerRun, OracleComp.simulateQ_flattenStateT_run, StateT.run_bind, StateT.run_pure,
    bind_assoc, pure_bind]
  rfl

/-- **Hops 2 and 3.** Telling the real flagged game from the ideal one is at most what the forger
wins in VCVio's EUF-CMA experiment for Schnorr. -/
theorem adv_le_forger (D : Dist (qspec (GI F G M))) :
    adv D (V g false false) (V g true false) ≤
      ((forger g D).advantage (FiatShamir.runtime (Commit := G) (Chal := F) M)).toReal := by
  refine (adv_le_flag₂ g D).trans
    (ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) ?_)
  rw [SignatureAlg.unforgeableAdv.advantage, unforgeableExp_forger]
  exact flag_le_check g D


/-! ## The forger's queries -/

omit [Inhabited M] in
/-- A program never asked a `p`-query is `p`-bounded by zero. -/
theorem isQueryBoundP_zero_of_forall_not {ι α : Type} {spec : OracleSpec ι}
    (oa : OracleComp spec α) (p : ι → Prop) [DecidablePred p] (h : ∀ t, ¬ p t) :
    oa.IsQueryBoundP p 0 := by
  induction oa using OracleComp.inductionOn with
  | pure x => trivial
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (h t), fun u => by simpa [h t] using ih u⟩

/-- **The forger's queries are bounded** by the distinguisher's: at most one signing query and
one hash query per question it asks, none per coin. -/
theorem forger_queryBound (D : Dist (qspec (GI F G M))) (q : ℕ) (hD : D.IsQueryBoundP isAsk q)
    (pk : G) :
    FiatShamir.signHashQueryBound (M := M) (Commit := G) (Chal := F) (S' := G × F)
      (oa := (forger g D).main pk) q q := by
  have hvfS : ∀ m s, (simulateQ (advHash (F := F) (G := G) (M := M)) (vf g pk m s)).IsQueryBoundP
      (· matches .inr _) 0 :=
    fun m s => IsQueryBoundP.simulateQ_of_step
      (isQueryBoundP_zero_of_forall_not _ (fun _ => False) fun _ h => h)
      (fun _ h => h.elim) (fun t _ => by simp)
  have hvfH : ∀ m s, (simulateQ (advHash (F := F) (G := G) (M := M)) (vf g pk m s)).IsQueryBoundP
      (· matches .inl (.inr _)) 1 := by
    intro m s
    refine IsQueryBoundP.simulateQ_of_step (p := fun _ => True) ?_ (fun t _ => by simp)
      (fun _ h => (h trivial).elim)
    simp [vf]
  simp only [forger, FiatShamir.signHashQueryBound]
  constructor
  · refine (isQueryBoundP_bind (IsQueryBoundP.simulateQ_run_of_step hD ?_ ?_ _)
      fun _ _ => isQueryBoundP_pure _ _ 0).mono (by simp)
    · intro t ht st
      rcases t with t | ⟨(_ | _ | _ | _) | e, x⟩
      · simp [isAsk] at ht
      · simp [forgerH]
      · obtain ⟨⟨l, r⟩, b⟩ := st
        cases b <;> simp [forgerH, StateT.run_lift, isQueryBoundP_map_iff]
      · obtain ⟨m, s⟩ := x
        simp [forgerH, StateT.run_lift, isQueryBoundP_map_iff]
        exact (hvfS m s).mono (Nat.zero_le _)
      · simp [forgerH, StateT.run_lift]
      · exact nomatch e
    · intro t ht st
      rcases t with t | ⟨(_ | _ | _ | _) | e, x⟩ <;> simp [isAsk] at ht
      simp [forgerH, StateT.run_lift]
  · refine (isQueryBoundP_bind (IsQueryBoundP.simulateQ_run_of_step hD ?_ ?_ _)
      fun _ _ => isQueryBoundP_pure _ _ 0).mono (by simp)
    · intro t ht st
      rcases t with t | ⟨(_ | _ | _ | _) | e, x⟩
      · simp [isAsk] at ht
      · simp [forgerH]
      · obtain ⟨⟨l, r⟩, b⟩ := st
        cases b <;> simp [forgerH, StateT.run_lift, isQueryBoundP_map_iff]
      · obtain ⟨m, s⟩ := x
        simp [forgerH, StateT.run_lift, isQueryBoundP_map_iff]
        exact hvfH m s
      · simp [forgerH, StateT.run_lift]
      · exact nomatch e
    · intro t ht st
      rcases t with t | ⟨(_ | _ | _ | _) | e, x⟩ <;> simp [isAsk] at ht
      simp [forgerH, StateT.run_lift]

end ACSchnorr.EUF
