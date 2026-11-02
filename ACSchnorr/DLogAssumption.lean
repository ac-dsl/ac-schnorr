/-
# `dlogBest` is the specification's own DLog assumption

`ACSchnorr.Strength` leaves `dlogBest q`, the best DLog advantage of Schnorr's reduction, a *defined*
quantity. Here it is tied to the specification's `dlog` (`DLOG ~[eps_dlog] DLOGIDEAL`): the reduction
is a distinguisher of the two resources that asks two questions, the challenge and one guess, and
runs the adversary in between on its own coins (`dlogProg`). It wins `DLOG` exactly as often as the
adversary wins VCVio's DLog experiment, and never `DLOGIDEAL` (`dist_dlogProg`). So any bound on telling
the pair apart within two questions bounds `dlogBest` (`dlogBest_le`).
-/
import ACSchnorr.Strength

open OracleSpec OracleComp ACClassical.VCVio ACSchnorr.ROM ACLang AcSpec

noncomputable section

set_option linter.deprecated false

namespace ACSchnorr

variable (F G : Type) [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G] (g : G)

/-- The face of `DLOG`. -/
abbrev DI : AC.Interface ACClassical.KlPMF := (DLOG.H F G).iface ⊕ᵢ DLOG.E.iface

/-- **The distinguisher a DLog adversary makes**: ask for the point, run the adversary on it (coins
only), guess. Two questions. -/
def dlogProg (A : DiffieHellman.DLogAdversary F G) : VProg (DI F G) Bool := do
  let p ← (liftM ((qspec (DI F G)).query ⟨.inl .Challenge, ()⟩) : OracleComp (unifSpec + qspec (DI F G)) G)
  let y ← (liftM (A g p) : OracleComp (unifSpec + qspec (DI F G)) F)
  (liftM ((qspec (DI F G)).query ⟨.inl .Guess, y⟩) : OracleComp (unifSpec + qspec (DI F G)) Bool)

omit [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G] in
theorem dlogProg_bound (A : DiffieHellman.DLogAdversary F G) :
    (dlogProg F G g A).IsQueryBoundP isAsk 2 := by
  unfold dlogProg
  have one : ∀ t : (qspec (DI F G)).Domain, IsQueryBoundP
      (liftM ((qspec (DI F G)).query t) : OracleComp (unifSpec + qspec (DI F G)) _) isAsk 1 :=
    fun t => (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
  refine (isQueryBoundP_bind (n := 1) (m := 1) (one _) fun p _ => ?_).mono (le_refl _)
  refine (isQueryBoundP_bind (n := 0) (m := 1) ?_ fun y _ => one _)
  exact IsQueryBoundP.liftComp_subSpec (p := fun _ => False) (fun t => by simp [isAsk]; rfl)
    (EUF.isQueryBoundP_zero_of_forall_not _ _ fun _ h => h)

unseal_spec DLOG in
theorem DLOG_eq : DLOG F G g =
    (CIface.unsum (CIface.Handler.res (DLOG.init F) (DLOG.handler F G g))).toConv := rfl

omit [DecidableEq F] in
unseal_spec DLOGIDEAL in
theorem DLOGIDEAL_eq : DLOGIDEAL F G g =
    (CIface.unsum (CIface.Handler.res (DLOGIDEAL.init F) (DLOGIDEAL.handler F G g))).toConv := rfl

/-- A coin program run under the game's coin handler is itself, the memory untouched. -/
theorem toPMF_run_coins {σ α : Type} (oa : ProbComp α) (s : σ) :
    toPMF ((simulateQ (coins σ) oa).run s) = (toPMF oa).map fun a => (a, s) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [PMF.pure_map]
  | query_bind t k ih =>
    rw [simulateQ_query_bind]
    simp [coins, StateT.run_bind, StateT.run_lift, toPMF_bind, ih, PMF.map_bind]

theorem real_run (A : DiffieHellman.DLogAdversary F G) [SampleableType F] :
    𝒟[(gameOf (DLOG.init F) (DLOG.handler F G g)).run (dlogProg F G g A)] =
      𝒟[DiffieHellman.dlogExp g A] := by
  apply evalDist_eq_of_toPMF
  unfold dlogProg Game.run DiffieHellman.dlogExp
  simp only [Game.handler, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    QueryImpl.simulateQ_add_liftM_query_right, ← OracleComp.liftComp_eq_liftM,
    QueryImpl.simulateQ_add_liftComp_left, StateT.run_mk]
  simp [DLOG.handler.eq_def, DLOG.init, toPMF_toP, toPMF_uniformSample, toPMF_run_coins, Eff.uniform,
    PMF.bind_map, Function.comp_def, PMF.pure_map]
  rfl

omit [DecidableEq F] in
theorem ideal_run (A : DiffieHellman.DLogAdversary F G) [SampleableType F] :
    (𝒟[(gameOf (DLOGIDEAL.init F) (DLOGIDEAL.handler F G g)).run (dlogProg F G g A)] {true}).toReal = 0 := by
  have h : 𝒟[(gameOf (DLOGIDEAL.init F) (DLOGIDEAL.handler F G g)).run (dlogProg F G g A)] =
      𝒟[(pure false : ProbComp Bool)] := by
    apply evalDist_eq_of_toPMF
    unfold dlogProg Game.run
    simp only [Game.handler, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
      QueryImpl.simulateQ_add_liftM_query_right, ← OracleComp.liftComp_eq_liftM,
      QueryImpl.simulateQ_add_liftComp_left, StateT.run_mk]
    simp [DLOGIDEAL.handler.eq_def, DLOGIDEAL.init, toPMF_toP, toPMF_run_coins,
      Eff.uniform, PMF.pure_map]
  rw [h]; simp

/-- **A DLog adversary is a distinguisher of `DLOG` and `DLOGIDEAL`**, which asks two questions and
wins as often as the adversary does in the DLog experiment. -/
theorem dist_dlogProg [SampleableType F] (A : DiffieHellman.DLogAdversary F G) :
    AC.dist (denDist (dlogProg F G g A)) (DLOG F G g) (DLOGIDEAL F G g) =
      (Pr[= true | DiffieHellman.dlogExp g A]).toReal := by
  rw [AC.dist, obs_denDist, obs_denDist, DLOG_eq, DLOGIDEAL_eq, accept_res, accept_res, ideal_run,
    real_run]
  rw [sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  simp [probOutput_def]

variable (M : Type) [DecidableEq G] [DecidableEq M]

/-- **`dlogBest` is the spec's own DLog assumption, at the reduction's distinguisher**: if telling
`DLOG` from `DLOGIDEAL` costs at most `B` for every distinguisher asking two questions (the assumption
`dlog`, in `vcvQueries`), the reduction's DLog advantage, for forgers of every size, is at most `B`:
the reduction is a two-question distinguisher (`dlogProg`). -/
theorem dlogBest_le (hg : Function.Bijective (· • g : F → G)) {B : ℝ} (hB : 0 ≤ B) (q : ℕ)
    (h : ∀ D ∈ vcvQueries.cls 2, AC.dist D (DLOG F G g) (DLOGIDEAL F G g) ≤ B) :
    dlogBest F G M g q ≤ B := by
  rw [dlogBest, dif_pos hg]
  let _ : Fintype G := Fintype.ofBijective _ hg
  let _ : SampleableType F := SampleableType.ofFintype F
  let _ : SampleableType G := SampleableType.ofFintype G
  refine Real.sSup_le (fun x ⟨adv, _, hx⟩ => hx ▸ ?_) hB
  have key := dist_dlogProg F G g (Schnorr.dlogReduction F G g M adv q)
  have hb := h _ (denDist_mem _ (dlogProg_bound F G g (Schnorr.dlogReduction F G g M adv q)))
  rw [key] at hb
  convert hb

/-- info: 'ACSchnorr.dlogBest_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dlogBest_le

end ACSchnorr
