/-
# How strong Schnorr's channel is, in bits

The discharge of `euf` in ac-classical's `vcvQueries`, and the strength of the channel.

A distinguisher of `SIGREAL` and `SIGIDEAL` written as a VCVio program asking at most `q` questions
yields a forger asking at most `q` signing and `q` hash queries (`EUF.forger_queryBound`), which
wins VCVio's EUF-CMA experiment at least as often (`EUF.adv_le_forger`, `EUF.real_equiv`); and
Pointcheval–Stern (`Schnorr.signature_euf_cma`) turns any such forger into a DLog adversary. So

    eps D ≤ q · 2q / |F| + (q + 1) / |F| + √((q + 1) · dlogBest q)

where **`dlogBest q`** is a *defined* quantity: the best DLog advantage of Schnorr's reduction,
applied to forgers within `q`. Nothing here assumes it small. In a cost model that cannot measure
time it is not (a reduction may compute logarithms in Lean, for free), so it is left as it is.
`dlogBest_le` (`ACSchnorr.DLogAssumption`) ties it to the specification's own `dlog`: it is at most
any bound on telling `DLOG` from `DLOGIDEAL` within two questions. Bits are read **under a
conjecture** (`pollard_rho`): the best attack known, Pollard's rho, given
the reduction's work — about twice the forger's queries — succeeds with probability about
`(2q + 2)² / |F|`. That estimate enters only the display (`@[conjecture]`).
-/
import ACSchnorr.VCVio.Games
import ACSchnorr.Proofs.Authenticate
import ACClassical.VCVio

open OracleSpec OracleComp ACClassical.VCVio ACSchnorr.ROM ACLang AcSpec

noncomputable section

namespace ACSchnorr

/-- **Pointcheval–Stern's inequality, solved**: `x · (x/n - a) ≤ δ` gives `x ≤ n·a + √(n·δ)`. -/
theorem le_of_mul_sub_le {x a n δ : ℝ} (ha : 0 ≤ a) (hn : 0 < n) (hδ : 0 ≤ δ)
    (h : x * (x / n - a) ≤ δ) : x ≤ n * a + Real.sqrt (n * δ) := by
  by_contra! hlt
  set s := Real.sqrt (n * δ) with hs_def
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = n * δ := Real.mul_self_sqrt (by positivity)
  have h1 : s / n < x / n - a := by
    rw [lt_sub_iff_add_lt, div_add' _ _ _ hn.ne', div_lt_div_iff_of_pos_right hn]
    linarith
  have h2 : s < x := by nlinarith
  have h3 : s * (s / n) < x * (x / n - a) := by
    have : 0 ≤ s / n := by positivity
    nlinarith
  have h4 : s * (s / n) = δ := by
    rw [mul_div_assoc', hss]; field_simp
  linarith


set_option linter.deprecated false

variable {F G M : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G]
  [DecidableEq G] [DecidableEq M] (g : G)

/-- **Pointcheval–Stern, in reals**: a forger asking at most `q` signing and `q` hash queries wins
the EUF-CMA experiment with probability at most the query terms plus the square root of what its
DLog reduction wins. -/
theorem advantage_le [DecidableEq F] [SampleableType F] [SampleableType G] (hg : Function.Bijective (· • g : F → G))
    (adv : SignatureAlg.unforgeableAdv (Schnorr.signature F G g M)) (q : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := G) (Chal := F) (S' := G × F)
      (oa := adv.main pk) q q) :
    (adv.advantage (FiatShamir.runtime (Commit := G) (Chal := F) M)).toReal ≤
      q * (q + q) / Fintype.card F + (q + 1) / Fintype.card F +
        Real.sqrt ((q + 1) *
          (Pr[= true | DiffieHellman.dlogExp g (Schnorr.dlogReduction F G g M adv q)]).toReal) := by
  have ps := Schnorr.signature_euf_cma F G g hg M adv q q hQ
  simp only at ps
  set ε := adv.advantage (FiatShamir.runtime (Commit := G) (Chal := F) M)
  set c : ENNReal := (q : ENNReal) * (q + q) * ((Fintype.card F : ENNReal)⁻¹)
  set P := Pr[= true | DiffieHellman.dlogExp g (Schnorr.dlogReduction F G g M adv q)]
  have hεt : ε ≠ ⊤ := MeasureTheory.measure_ne_top _ _
  have hct : c ≠ ⊤ := by
    simp only [c]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) (by simp)
  have hPt : P ≠ ⊤ := probOutput_ne_top
  set ε' := ε - c with hε'
  have hε't : ε' ≠ ⊤ := ne_top_of_le_ne_top hεt tsub_le_self
  have hn : (0 : ℝ) < q + 1 := by positivity
  have hcard : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hinv : (FiatShamir.challengeSpaceInv F).toReal = (Fintype.card F : ℝ)⁻¹ := by
    simp [FiatShamir.challengeSpaceInv]
  have hinvt : FiatShamir.challengeSpaceInv F ≠ ⊤ := by simp [FiatShamir.challengeSpaceInv]
  have hdiv : (ε' / (q + 1)).toReal = ε'.toReal / (q + 1) := by
    rw [ENNReal.toReal_div]; congr 1
  have hx : ε'.toReal ≤ (q + 1) * (Fintype.card F : ℝ)⁻¹ + Real.sqrt ((q + 1) * P.toReal) := by
    by_cases hle : ε' / (q + 1) ≤ FiatShamir.challengeSpaceInv F
    · have h1 := ENNReal.toReal_mono hinvt hle
      rw [hdiv, hinv, div_le_iff₀ hn] at h1
      linarith [Real.sqrt_nonneg ((q + 1) * P.toReal)]
    · rw [not_le] at hle
      have h1 := ENNReal.toReal_mono hPt ps
      rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hle.le
        (ENNReal.div_ne_top hε't (by simp)), hdiv, hinv] at h1
      exact le_of_mul_sub_le (by positivity) hn ENNReal.toReal_nonneg h1
  have hle : ε ≤ ε' + c := le_tsub_add
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hε't, hct⟩) hle
  rw [ENNReal.toReal_add hε't hct] at h2
  have hc : c.toReal = q * (q + q) / Fintype.card F := by
    simp [c, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv]
    left; rw [← Nat.cast_add, ENNReal.toReal_natCast]; push_cast; ring
  rw [hc] at h2
  have : (q + 1) * (Fintype.card F : ℝ)⁻¹ = (q + 1) / Fintype.card F := by ring
  linarith


variable (F G M)

open scoped Classical in
/-- **The best DLog advantage of Schnorr's reduction** (`Schnorr.dlogReduction`, Pointcheval–Stern),
applied to forgers asking at most `q` signing and `q` hash queries; `1` when `· • g` is not a
bijection, where the reduction promises nothing. Defined, not computed. -/
def dlogBest (q : ℕ) : ℝ :=
  if hg : Function.Bijective (· • g : F → G) then
    letI : DecidableEq F := Classical.decEq F
    letI : Fintype G := Fintype.ofBijective _ hg
    letI : SampleableType F := SampleableType.ofFintype F
    letI : SampleableType G := SampleableType.ofFintype G
    sSup {x | ∃ adv : SignatureAlg.unforgeableAdv (Schnorr.signature F G g M),
      (∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := G) (Chal := F) (S' := G × F)
        (oa := adv.main pk) q q) ∧
      x = (Pr[= true | DiffieHellman.dlogExp g (Schnorr.dlogReduction F G g M adv q)]).toReal}
  else 1

/-- **The bound on `euf`** within `q` questions: the query terms of Pointcheval–Stern, and the
square root of the reduction's best DLog advantage. -/
def eufBound (q : ℕ) : ℝ :=
  q * (q + q) / Fintype.card F + (q + 1) / Fintype.card F + Real.sqrt ((q + 1) * dlogBest F G M g q)

/-- **The best attack known, as an estimate of `dlogBest`**: Pollard's rho, with the reduction's
work — two runs of a forger asking `q + 1` hashes — finds a discrete logarithm in a group of order
`|F|` with probability about `(2q + 2)² / |F|`. A conjecture about time, which `vcvQueries` does not
measure: it enters only `#strength`'s figure. -/
@[conjecture dlogBest] def pollardRho (F G M : Type) [Field F] [Fintype F] [AddCommGroup G]
    [Module F G] [DecidableEq G] [DecidableEq M] (_g : G) (q : ℕ) : ℝ :=
  (2 * q + 2 : ℝ) ^ 2 / Fintype.card F


variable {F G M}

unseal_spec SIGREAL in
theorem SIGREAL_eq : SIGREAL F G M g =
    (CIface.unsum (CIface.Handler.res (SIGREAL.init F G M g) (SIGREAL.handler F G M g))).toConv :=
  rfl

unseal_spec SIGIDEAL in
theorem SIGIDEAL_eq : SIGIDEAL F G M g =
    (CIface.unsum (CIface.Handler.res (SIGIDEAL.init F G M g) (SIGIDEAL.handler F G M g))).toConv :=
  rfl

omit [Fintype F] [Field F] [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq M] in
/-- The advantage of one distinguisher is at most `1`. -/
theorem adv_le_one {ι : Type} {spec : OracleSpec ι} (D : Dist spec) (R S : Game spec) :
    adv D R S ≤ 1 := by
  have h₁ : (𝒟[R.run D] {true}).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)
  have h₂ : (𝒟[S.run D] {true}).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)
  rw [adv, abs_le]
  constructor <;> linarith [ENNReal.toReal_nonneg (a := 𝒟[R.run D] {true}),
    ENNReal.toReal_nonneg (a := 𝒟[S.run D] {true})]

theorem eufBound_nonneg (q : ℕ) : 0 ≤ eufBound F G M g q := by
  unfold eufBound; positivity

/-- **Telling `SIGREAL` from `SIGIDEAL` within `q` questions costs at most `eufBound q`.** -/
theorem dist_le (q : ℕ) (D : AC.Distinguisher (EUF.GI F G M)) (hD : D ∈ vcvQueries.cls q) :
    AC.dist D (SIGREAL F G M g) (SIGIDEAL F G M g) ≤ eufBound F G M g q := by
  obtain ⟨D', hb, he⟩ := hD
  have hdist : AC.dist D (SIGREAL F G M g) (SIGIDEAL F G M g) =
      adv D' (gameOf (SIGREAL.init F G M g) (SIGREAL.handler F G M g))
        (gameOf (SIGIDEAL.init F G M g) (SIGIDEAL.handler F G M g)) := by
    rw [AC.dist, he, he, SIGREAL_eq, SIGIDEAL_eq, accept_res, accept_res, adv]
  rw [hdist]
  by_cases hg : Function.Bijective (· • g : F → G)
  swap
  · refine (adv_le_one _ _ _).trans ?_
    have hd : dlogBest F G M g q = 1 := by rw [dlogBest, dif_neg hg]
    have h1 : 1 ≤ Real.sqrt ((q + 1) * dlogBest F G M g q) := by
      rw [hd, mul_one, Real.one_le_sqrt]; linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
    unfold eufBound
    have : (0 : ℝ) ≤ q * (q + q) / Fintype.card F + (q + 1) / Fintype.card F := by positivity
    linarith
  let : DecidableEq F := Classical.decEq F
  let : Fintype G := Fintype.ofBijective _ hg
  let : SampleableType F := SampleableType.ofFintype F
  let : SampleableType G := SampleableType.ofFintype G
  rw [adv_congr (EUF.real_equiv g) (EUF.ideal_equiv g)]
  rcases isEmpty_or_nonempty M with hM | hM
  · -- no message: nothing can be signed or checked, and the two games are one
    have : EUF.flagged (F := F) (M := M) g false false = EUF.flagged g true false := by
      funext t
      rcases t with ⟨(_ | _ | _ | _) | e, x⟩
      · rfl
      · rfl
      · exact (hM.false x.1).elim
      · rfl
      · exact nomatch e
    simp only [EUF.V, this, adv, sub_self, abs_zero]
    exact eufBound_nonneg g q
  let : Inhabited M := Classical.inhabited_of_nonempty hM
  refine (EUF.adv_le_forger g D').trans ((advantage_le g hg _ q
    (EUF.forger_queryBound g D' q hb)).trans ?_)
  unfold eufBound
  gcongr
  rw [dlogBest, dif_pos hg]
  refine le_csSup ⟨1, fun x ⟨_, _, hx⟩ => hx ▸ ?_⟩ ⟨_, EUF.forger_queryBound g D' q hb, rfl⟩
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp [probOutput_le_one])


/-- **`euf`, discharged in the VCVio queries model**: within `q` questions, `SIGREAL` is
`SIGIDEAL`'s ideal up to Pointcheval–Stern's query terms and the square root of the best DLog
advantage of Schnorr's reduction. An ac-core statement, as every discharge is. -/
@[discharges euf] theorem euf_vcv :
    ∀ q, AC.Secure (vcvQueries.cls q) (SIGREAL F G M g) (AC.Converter.id _) (SIGIDEAL F G M g)
      (AC.Converter.id _) fun _ =>
        q * (q + q) / Fintype.card F + (q + 1) / Fintype.card F +
          Real.sqrt ((q + 1) * dlogBest F G M g q) :=
  fun q => secure_id_iff.2 fun D hD => dist_le g q D hD

end ACSchnorr

/-! ## The channel, in bits -/

namespace ACSchnorr

open AcSpec

-- The channel's strength in the VCVio queries model, as a theorem: an `AC.ConstructsAgainst`
-- against the distinguishers within `b`, at the bound above, from the channel's statement (proved:
-- `sign_then_verify_holds`, so `sign_then_verify_strong` below holds outright).
strength sign_then_verify_secure in vcvQueries

/--
info: strength of sign_then_verify_secure
  in vcvQueries
    security      b ↦ ↑(2 * b) * (↑(2 * b) + ↑(2 * b)) / ↑(Fintype.card F) + (↑(2 * b) + 1) / ↑(Fintype.card F) +
  √((↑(2 * b) + 1) * dlogBest F G M g (2 * b))
    availability  b ↦ ↑(2 * b) * (↑(2 * b) + ↑(2 * b)) / ↑(Fintype.card F) + (↑(2 * b) + 1) / ↑(Fintype.card F) +
  √((↑(2 * b) + 1) * dlogBest F G M g (2 * b))
    under conjecture dlogBest by pollardRho: the best attack known, not a theorem (the cost model does not measure time)
    at b = 2 ^ 64, Fintype.card = 2 ^ 256: security 2^-29.50 (29 bits), availability 2^-29.50 (29 bits), in floating point
-/
#guard_msgs in
#strength sign_then_verify_secure in vcvQueries at b := 2 ^ 64, Fintype.card := 2 ^ 256

/--
info: strength of sign_then_verify_secure
  in vcvQueries
    security      b ↦ ↑(2 * b) * (↑(2 * b) + ↑(2 * b)) / ↑(Fintype.card F) + (↑(2 * b) + 1) / ↑(Fintype.card F) +
  √((↑(2 * b) + 1) * dlogBest F G M g (2 * b))
    availability  b ↦ ↑(2 * b) * (↑(2 * b) + ↑(2 * b)) / ↑(Fintype.card F) + (↑(2 * b) + 1) / ↑(Fintype.card F) +
  √((↑(2 * b) + 1) * dlogBest F G M g (2 * b))
    under conjecture dlogBest by pollardRho: the best attack known, not a theorem (the cost model does not measure time)
    at b = 2 ^ 30, Fintype.card = 2 ^ 256: security 2^-80.50 (80 bits), availability 2^-80.50 (80 bits), in floating point
-/
#guard_msgs in
#strength sign_then_verify_secure in vcvQueries at b := 2 ^ 30, Fintype.card := 2 ^ 256

-- Both steps are proved (`Proofs/SigScheme.lean`, `Proofs/Authenticate.lean`).
/--
info: budget of sign_then_verify_secure
  steps
    sig_scheme_secure     D ↦ eps F G M (D ↩ sig_scheme_secure.rho F G M), available within D ↦ eps F G M (D ↩ sig_scheme_secure.rhoA F G M)   [euf]   proved   sig_scheme_holds
    authenticate_secure   exact                                                                                                                        proved   authenticate_holds
  total
    security      D ↦ eps F G M (D ↩ (authenticate F G M ‖ id) ↩ (ACStd.WIRE (M ×
     G × F) ; id ‖ id) ↩ sig_scheme_secure.rho F G M) + 0
    availability  D ↦ eps F G M (D ↩ (authenticate F G M ‖ id) ↩ (id ‖ authenticate_secure.zeta F G M) ↩ (ACStd.WIRE (M ×
     G × F) ; id ‖ id ; id ‖ ACStd.relayWire (M × G × F)) ↩ sig_scheme_secure.rhoA F G M) + 0
  1 assumption over 2 steps; 2 of 2 proved; no side condition
  assumptions
    euf   eps   Lib.Signature   discharged by euf_vcv
-/
#guard_msgs in
#budget sign_then_verify_secure

/-- **Schnorr's channel, in the VCVio queries model**: against the distinguishers asking at most `b`
questions, it builds the authenticated channel with the error `#strength` shows. A theorem with
no hypothesis: the steps are proved, `euf` discharged. -/
theorem sign_then_verify_strong (F G M : Type) [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G]
    [Module F G] [DecidableEq G] [DecidableEq M] (g : G) :
    type_of% (sign_then_verify_secure.strength F G M g (sign_then_verify_holds F G M g)) :=
  sign_then_verify_secure.strength F G M g (sign_then_verify_holds F G M g)

/--
info: 'ACSchnorr.sign_then_verify_strong' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sign_then_verify_strong

/-- info: 'ACSchnorr.euf_vcv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms euf_vcv

/--
info: 'ACSchnorr.sign_then_verify_secure.strength' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sign_then_verify_secure.strength

end ACSchnorr
