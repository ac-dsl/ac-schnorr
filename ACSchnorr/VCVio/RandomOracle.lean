/-
# The random oracle's table

A random oracle for `D →ₒ R` is a lazily filled table (VCVio's `QueryCache`, which is ac-lang's
`Map` by another name): a fresh uniform answer the first time a point is asked, the same answer
after. Ported from AC_DSL (`AcDsl/Classical/RandomOracle.lean`), the facts the unforgeability
argument rests on: **the table only grows** (`runRO_ext`, `runVf_ext`), and **once a hash-only
program has run, the table fixes its outcome** (`runVf_fixes`) — so a forgery recorded when it
verified still verifies at the end of the experiment.
-/
import ACClassical.VCVio.Game
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation

open OracleSpec OracleComp

namespace ACSchnorr.ROM

variable {D R : Type} [DecidableEq D] [SampleableType R]

/-- The table of a random oracle for `D →ₒ R`. -/
abbrev ROCache (D R : Type) := (D →ₒ R).QueryCache

/-- Coins forwarded, hash queries answered by the table. -/
abbrev roImpl (D R : Type) [DecidableEq D] [SampleableType R] :
    QueryImpl (unifSpec + (D →ₒ R)) (StateT (ROCache D R) ProbComp) :=
  unifFwdImpl (D →ₒ R) + (D →ₒ R).randomOracle

/-- One hash query against the table. -/
abbrev roQuery (t : D) : StateT (ROCache D R) ProbComp R := (D →ₒ R).randomOracle t

/-- Run a scheme program against the table: coins forwarded, hash queries answered. -/
abbrev runRO {α : Type} (oa : OracleComp (unifSpec + (D →ₒ R)) α) :
    StateT (ROCache D R) ProbComp α :=
  simulateQ (roImpl D R) oa

/-- Run a hash-only program (a verification) against the table. -/
abbrev runVf {α : Type} (oa : OracleComp (D →ₒ R) α) : StateT (ROCache D R) ProbComp α :=
  simulateQ (D →ₒ R).randomOracle oa

/-! ## The table only grows -/

/-- `c'` extends `c`: every answer `c` has given, `c'` gives too. -/
def ROCache.Ext (c c' : ROCache D R) : Prop := ∀ t u, c t = some u → c' t = some u

omit [DecidableEq D] [SampleableType R] in
theorem ROCache.Ext.refl (c : ROCache D R) : ROCache.Ext c c := fun _ _ h => h

omit [DecidableEq D] [SampleableType R] in
theorem ROCache.Ext.trans {c₁ c₂ c₃ : ROCache D R} (h₁ : ROCache.Ext c₁ c₂)
    (h₂ : ROCache.Ext c₂ c₃) : ROCache.Ext c₁ c₃ := fun t u h => h₂ t u (h₁ t u h)

/-- A hash query only adds to the table. -/
theorem roQuery_ext (t : D) (c : ROCache D R) :
    ∀ p ∈ support ((roQuery t).run c), ROCache.Ext c p.2 := by
  intro p hp
  simp only [roQuery, randomOracle.run_eq] at hp
  rcases hc : c t with _ | u
  · simp only [hc, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hp
    obtain ⟨v, -, rfl⟩ := hp
    intro t' u' h'
    by_cases ht : t' = t
    · subst ht; simp [hc] at h'
    · simpa [QueryCache.cacheQuery_of_ne _ _ ht] using h'
  · simp only [hc, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact ROCache.Ext.refl _

/-- Running a scheme program against the table only adds to it. -/
theorem runRO_ext {α : Type} (oa : OracleComp (unifSpec + (D →ₒ R)) α) (c : ROCache D R) :
    ∀ p ∈ support ((runRO oa).run c), ROCache.Ext c p.2 := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a => intro p hp; simp at hp; subst hp; exact ROCache.Ext.refl _
  | query_bind t k ih =>
    intro p hp
    simp only [runRO, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hp
    obtain ⟨q, hq, hp⟩ := hp
    rcases t with n | t
    · have hc : q.2 = c := by
        simp [roImpl, unifFwdImpl] at hq
        obtain ⟨_, rfl⟩ := hq; rfl
      exact hc ▸ ih q.1 q.2 p hp
    · exact (roQuery_ext t c q hq).trans (ih q.1 q.2 p hp)

/-- Running a verification against the table only adds to it. -/
theorem runVf_ext {α : Type} (oa : OracleComp (D →ₒ R) α) (c : ROCache D R) :
    ∀ p ∈ support ((runVf oa).run c), ROCache.Ext c p.2 := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a => intro p hp; simp at hp; subst hp; exact ROCache.Ext.refl _
  | query_bind t k ih =>
    intro p hp
    simp only [runVf, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hp
    obtain ⟨q, hq, hp⟩ := hp
    exact (roQuery_ext t c q hq).trans (ih q.1 q.2 p hp)

/-- After a hash query, the table holds its answer. -/
theorem roQuery_cached (t : D) (c : ROCache D R) :
    ∀ p ∈ support ((roQuery t).run c), p.2 t = some p.1 := by
  intro p hp
  simp only [roQuery, randomOracle.run_eq] at hp
  rcases hc : c t with _ | u
  · simp only [hc, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hp
    obtain ⟨v, -, rfl⟩ := hp
    simp
  · simp only [hc, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact hc

/-- A hash query at a point the table holds is answered from it, and draws nothing. -/
theorem roQuery_hit {t : D} {c : ROCache D R} {u : R} (h : c t = some u) :
    (roQuery t).run c = pure (u, c) := by
  simp [roQuery, h]

/-! ## A recorded outcome stays fixed -/

/-- The table `c` **fixes** the outcome `a` of a hash-only program: against `c`, or any table
extending it, the program answers `a` without drawing anything. -/
def ROCache.Fixes {α : Type} (c : ROCache D R) (q : OracleComp (D →ₒ R) α) (a : α) : Prop :=
  ∀ c', ROCache.Ext c c' → (runVf q).run c' = pure (a, c')

theorem ROCache.Fixes.mono {α : Type} {c c₁ : ROCache D R} {q : OracleComp (D →ₒ R) α} {a : α}
    (h : c.Fixes q a) (hc : ROCache.Ext c c₁) : c₁.Fixes q a :=
  fun c' hc' => h c' (hc.trans hc')

/-- **Once run, a hash-only program's outcome is fixed** by the table it leaves. -/
theorem runVf_fixes {α : Type} (q : OracleComp (D →ₒ R) α) (c : ROCache D R) :
    ∀ p ∈ support ((runVf q).run c), ROCache.Fixes p.2 q p.1 := by
  induction q using OracleComp.inductionOn generalizing c with
  | pure a =>
    intro p hp c' _
    simp at hp; subst hp; simp
  | query_bind t k ih =>
    intro p hp c' hc'
    simp only [runVf, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hp
    obtain ⟨x, hx, hp⟩ := hp
    have hhit : c' t = some x.1 :=
      (runVf_ext (k x.1) x.2 p hp).trans hc' t x.1 (roQuery_cached t c x hx)
    simp only [runVf, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind]
    change (roQuery t).run c' >>= _ = _
    rw [roQuery_hit hhit, pure_bind]
    exact ih x.1 x.2 p hp c' hc'

end ACSchnorr.ROM
