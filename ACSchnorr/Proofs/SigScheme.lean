/-
# Schnorr's scheme builds ideal signatures, as far as it is unforgeable

`sig_scheme_secure.statement`, proved: each side's error is `euf`'s at the distinguisher with the
reduction absorbed, with equality. Both sides are `dist_le_reindex`: the real world is `SIGREAL`
under the reduction (`rho`, or `rhoA` for availability), and the ideal world `SIGIDEAL` under it.

- *Ideal*: the same code once fused, so the identity coupling (`couple`).
- *Real*: `SIGREAL` keeps the list of what was signed, which the real world does not; the coupling
  forgets it. Signing `using ro` against `RO` and signing `using table` (the game's `Eff.lazy`) agree
  step by step: the oracle's handler is unfolded (`RO.handler.eq_def`), each draw is matched, and an
  entry already in the table is inserted again unchanged (`map_insert_self`).

(Cost: 105k heartbeats, ~10 s for the file.)
-/
import ACSchnorr.Lib.SignThenVerify
import ACClassical.Coupling

open AcSpec ACLang ACClassical.KlPMF

namespace ACSchnorr

/-- Two worlds equivalent to two others with `ρ` stacked on them are as far apart, for `D`, as the
others are for `D` with `ρ` absorbed. -/
theorem dist_le_reindex {P Q : AC.Interface ACClassical.KlPMF} {D : AC.Distinguisher Q}
    {X Y : AC.Converter AC.Interface.empty Q} {A B : AC.Converter AC.Interface.empty P}
    {ρ : AC.Converter P Q} (hX : X ≈ B.comp ρ) (hY : Y ≈ A.comp ρ) :
    AC.dist D X Y ≤ AC.dist (ρ.comp D) A B := by
  rw [AC.dist_congr hX hY, AC.dist_reindex, AC.dist_comm]

section lazy
variable {M G F : Type} [Field F] [Fintype F] [DecidableEq G] [DecidableEq M] {α : Type}

/-- `Eff.lazy` on the monad's `pure`, which fused code is written with. -/
@[simp] theorem lazy_pure_monad (a : α) (x : Map (M × G) F) :
    (pure a : Eff (CIface.oracle (C := ACClassical.KlPMF) (M × G) F) α).lazy
      (I := CIface.empty) x = pure (a, x) := rfl

omit [Field F] [Fintype F] [DecidableEq G] [DecidableEq M] in
/-- `Eff.route` on the monad's `pure`. -/
@[simp] theorem route_pure_monad {I : CIface ACClassical.KlPMF} (o : M × G → Eff I F) (a : α) :
    (pure a : Eff (CIface.oracle (C := ACClassical.KlPMF) (M × G) F) α).route o = pure a := rfl

omit [Field F] [Fintype F] in
/-- Inserting the value already held changes nothing. -/
theorem map_insert_self (x : Map (M × G) F) (d : M × G) (u : F) (h : x d = some u) :
    Map.insert x d u = x := by
  funext y
  by_cases hy : y = d
  · subst hy; simp [Map.insert, h]
  · simp [Map.insert, hy]

end lazy

/-- What is left of a real side once coupled: signing and verifying `using ro` against `RO` is
doing it `using table`, a draw and a table lookup at a time. -/
local macro "sig_lazy" : tactic => `(tactic| (
  all_goals fused_step [sign, verify, Eff.lazy, Eff.route, RO.handler.eq_def, lazy_pure_monad,
    route_pure_monad]
  all_goals (try refine congrArg (PMF.bind _) (funext fun r => ?_))
  all_goals split
  all_goals rename_i h
  all_goals first
    | fused_simp [h, map_insert_self _ _ _ h, PMF.bind_map, Function.comp_def]
    | fused_simp [h, PMF.bind_map, Function.comp_def]))

variable (F G M : Type) [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
  [DecidableEq M] (g : G)

/-- **Schnorr's scheme builds ideal signatures**, up to `euf` at the reduction. -/
theorem sig_scheme_holds : sig_scheme_secure.statement F G M g := by
  unfold sig_scheme_secure.statement
  constructor
  · intro D _
    beta_reduce
    rw [eps]
    refine (dist_le_reindex (A := SIGIDEAL F G M g) (B := SIGREAL F G M g) ?_ ?_).trans
      (le_of_eq (AC.dist_comm _ _ _))
    · refine AC.Converter.Equiv.symm ?_
      couple (fun (v : (G × F) × List M × Map (M × G) F × PUnit) => PMF.pure (v.2.2.1, v.1, ()))
        [SIGREAL, KEYREG, RO, sig_scheme, sig_scheme_secure, idle_keys, idle_oracle]
      · simp [PMF.map, Function.comp_def]
      sig_lazy
    · couple (fun v => PMF.pure v) [SIG, SIGIDEAL, sig_scheme_secure, idle_sig]
  · intro D _
    beta_reduce
    rw [eps]
    refine dist_le_reindex (A := SIGREAL F G M g) (B := SIGIDEAL F G M g) ?_ ?_
    · couple (fun v => PMF.pure v) [SIG, SIGIDEAL, sig_scheme_secure]
    · refine AC.Converter.Equiv.symm ?_
      couple (fun (v : (G × F) × List M × Map (M × G) F × PUnit) => PMF.pure (v.2.2.1, v.1, ()))
        [SIGREAL, KEYREG, RO, sig_scheme, sig_scheme_secure]
      · simp [PMF.map, Function.comp_def]
      sig_lazy

/-- **The channel, from the second step alone**: the first is proved. -/
theorem sign_then_verify_of_authenticate [DecidableEq F]
    (h : authenticate_secure.statement F G M g) : sign_then_verify_secure.statement F G M g :=
  sign_then_verify_secure.proof F G M g (sig_scheme_holds F G M g) h

/-- info: 'ACSchnorr.sig_scheme_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sig_scheme_holds

end ACSchnorr
