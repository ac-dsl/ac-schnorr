/-
# Lazy sampling commutes

A program asking a hash, run against a table that answers a point not asked before by a uniform
draw and keeps it (`Eff.lazy`), is a random function looked at lazily: **two such programs run one
after the other give the same results, and the same table, in either order** (`comm_lazy`). This is
what lets a simulator sign later, or judge earlier, than the world it simulates.

The proof is by induction on the programs, from two facts: a draw commutes with anything
(`PMF.bind_comm`), and two questions commute (`comm_query`: at one point both see one draw; at two,
two independent draws, kept in either order). Commuting is closed under sequencing (`comm_bind_left`,
`comm_bind_right`).
-/
import ACSchnorr.Algorithms
import ACClassical.Eff

open AcSpec ACLang ACClassical.KlPMF

noncomputable section

namespace ACSchnorr.Lazy

variable {D R : Type} [DecidableEq D] [Fintype R] [Nonempty R] [CanHold ACClassical.KlPMF D]
  [CanHold ACClassical.KlPMF R] {α β γ : Type}

/-- A program against a lazily filled table, as a computation: from a table, a distribution on
results and tables. -/
abbrev LRun (D R α : Type) := Map D R → PMF (α × Map D R)

/-- The program `p`, run lazily. -/
def lrun (p : Eff (CIface.oracle (C := ACClassical.KlPMF) D R) α) : LRun D R α :=
  fun m => toPMF (p.lazy (I := CIface.empty) m)

/-- `p` then `k` of its result, on the table `p` left. -/
def bindL (p : LRun D R α) (k : α → LRun D R β) : LRun D R β :=
  fun m => (p m).bind fun x => k x.1 x.2

/-- A uniform draw, the table untouched. -/
def drawL (X : Type) [Fintype X] [Nonempty X] : LRun D R X :=
  fun m => (PMF.uniformOfFintype X).map (·, m)

/-- A question at `d`: the table's answer, or a uniform draw, kept. -/
def queryL (d : D) : LRun D R R :=
  fun m => match m d with
    | some r => PMF.pure (r, m)
    | none => (PMF.uniformOfFintype R).map fun r => (r, m.insert d r)

/-- Running `p` then `f` lazily is running `p`, then `f` of its result on the table `p` left. -/
theorem lazy_bind {I : CIface ACClassical.KlPMF} (p : Eff (CIface.oracle (C := ACClassical.KlPMF) D R) α)
    (f : α → Eff (CIface.oracle (C := ACClassical.KlPMF) D R) β) (m : Map D R) :
    (p >>= f).lazy (I := I) m = p.lazy m >>= fun x => (f x.1).lazy x.2 := by
  induction p generalizing m with
  | pure a => rfl
  | draw X k ih => exact congrArg (Eff.draw X) (funext fun x => ih x m)
  | ask i d k ih =>
    show (Eff.ask i d fun a => k a >>= f).lazy m = _
    simp only [Eff.lazy]
    split
    · exact ih _ m
    · exact congrArg (Eff.draw R) (funext fun r => ih r _)

/-- `Eff.lazy` on the monad's `pure`, which code is written with. -/
@[simp] theorem lazy_pure {I : CIface ACClassical.KlPMF} (a : α) (m : Map D R) :
    (pure a : Eff (CIface.oracle (C := ACClassical.KlPMF) D R) α).lazy (I := I) m = pure (a, m) := rfl

theorem lazy_map {I : CIface ACClassical.KlPMF} (f : α → β)
    (p : Eff (CIface.oracle (C := ACClassical.KlPMF) D R) α) (m : Map D R) :
    (f <$> p).lazy (I := I) m = (fun x => (f x.1, x.2)) <$> p.lazy m := by
  rw [← bind_pure_comp, lazy_bind, ← bind_pure_comp]; rfl

theorem lrun_bind (p : Eff (CIface.oracle (C := ACClassical.KlPMF) D R) α)
    (f : α → Eff (CIface.oracle (C := ACClassical.KlPMF) D R) β) :
    lrun (p >>= f) = bindL (lrun p) fun a => lrun (f a) := by
  funext m; simp [lrun, bindL, lazy_bind]

@[simp] theorem lrun_pure (a : α) (m : Map D R) : lrun (.pure a) m = PMF.pure (a, m) := rfl

theorem lrun_draw (X : Type) [Fintype X] [Nonempty X]
    (k : X → Eff (CIface.oracle (C := ACClassical.KlPMF) D R) α) :
    lrun (.draw X k) = bindL (drawL X) fun x => lrun (k x) := by
  funext m; simp [lrun, bindL, drawL, Eff.lazy, PMF.bind_map, Function.comp_def]

theorem lrun_ask (d : D) (k : R → Eff (CIface.oracle (C := ACClassical.KlPMF) D R) α) :
    lrun (.ask () d k) = bindL (queryL d) fun r => lrun (k r) := by
  funext m
  simp only [lrun, bindL, queryL, Eff.lazy]
  split <;> rename_i h <;> simp [h, PMF.bind_map, Function.comp_def]

/-- **`p` and `q` commute**: run one after the other, from any table, the same results and the same
table, in either order. -/
def Comm (p : LRun D R α) (q : LRun D R β) : Prop :=
  ∀ m, (p m).bind (fun x => (q x.2).map fun y => ((x.1, y.1), y.2)) =
    (q m).bind (fun y => (p y.2).map fun x => ((x.1, y.1), x.2))

omit [DecidableEq D] [Fintype R] [Nonempty R] [CanHold ACClassical.KlPMF D] [CanHold ACClassical.KlPMF R] in
theorem Comm.symm {p : LRun D R α} {q : LRun D R β} (h : Comm p q) : Comm q p := by
  intro m
  have := congrArg (PMF.map fun z : (α × β) × Map D R => ((z.1.2, z.1.1), z.2)) (h m)
  simpa [PMF.map_bind, PMF.map_comp, Function.comp_def] using this.symm

omit [DecidableEq D] [Fintype R] [Nonempty R] [CanHold ACClassical.KlPMF D] [CanHold ACClassical.KlPMF R] in
theorem comm_bind_left {p : LRun D R α} {k : α → LRun D R γ} {q : LRun D R β} (hp : Comm p q)
    (hk : ∀ a, Comm (k a) q) : Comm (bindL p k) q := by
  intro m
  simp only [bindL, PMF.bind_bind, PMF.map_bind]
  calc (p m).bind (fun x => (k x.1 x.2).bind fun y => (q y.2).map fun z => ((y.1, z.1), z.2))
      = (p m).bind (fun x => (q x.2).bind fun z => (k x.1 z.2).map fun y => ((y.1, z.1), y.2)) := by
        congr 1; funext x; exact hk x.1 x.2
    _ = ((p m).bind fun x => (q x.2).map fun z => ((x.1, z.1), z.2)).bind
          (fun w => (k w.1.1 w.2).map fun y => ((y.1, w.1.2), y.2)) := by
        simp [PMF.bind_map, PMF.bind_bind, Function.comp_def]
    _ = ((q m).bind fun z => (p z.2).map fun x => ((x.1, z.1), x.2)).bind
          (fun w => (k w.1.1 w.2).map fun y => ((y.1, w.1.2), y.2)) := by rw [hp m]
    _ = (q m).bind (fun z => (p z.2).bind fun x => (k x.1 x.2).map fun y => ((y.1, z.1), y.2)) := by
        simp [PMF.bind_map, PMF.bind_bind, Function.comp_def]

omit [DecidableEq D] [Fintype R] [Nonempty R] [CanHold ACClassical.KlPMF D] [CanHold ACClassical.KlPMF R] in
theorem comm_bind_right {q : LRun D R β} {p : LRun D R α} {k : α → LRun D R γ} (hp : Comm q p)
    (hk : ∀ a, Comm q (k a)) : Comm q (bindL p k) :=
  (comm_bind_left hp.symm fun a => (hk a).symm).symm

omit [DecidableEq D] [Fintype R] [Nonempty R] [CanHold ACClassical.KlPMF D] [CanHold ACClassical.KlPMF R] in
theorem comm_pure_left (a : α) (q : LRun D R β) : Comm (fun m => PMF.pure (a, m)) q := by
  intro m; simp [PMF.map, Function.comp_def]

omit [DecidableEq D] [Fintype R] [Nonempty R] [CanHold ACClassical.KlPMF D] [CanHold ACClassical.KlPMF R] in
/-- A draw commutes with anything. -/
theorem comm_draw (X : Type) [Fintype X] [Nonempty X] (q : LRun D R β) : Comm (drawL X) q := by
  intro m
  simp only [drawL, PMF.bind_map, Function.comp_def]
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  exact PMF.bind_comm _ _ _

omit [Fintype R] [Nonempty R] [CanHold ACClassical.KlPMF D] [CanHold ACClassical.KlPMF R] in
theorem insert_comm (m : Map D R) {d e : D} (h : d ≠ e) (r s : R) :
    (m.insert d r).insert e s = (m.insert e s).insert d r := by
  funext x
  by_cases hd : x = d <;> by_cases he : x = e <;> simp_all [Map.insert]

omit [CanHold ACClassical.KlPMF D] [CanHold ACClassical.KlPMF R] in
/-- **Two questions commute.** -/
theorem comm_query (d e : D) : Comm (queryL (R := R) d) (queryL e) := by
  intro m
  by_cases hde : d = e
  · subst hde
    cases hd : m d <;> simp [queryL, hd, Map.insert, PMF.map, PMF.bind_bind, Function.comp_def]
  · cases hd : m d <;> cases he : m e <;>
      simp [queryL, hd, he, Map.insert, hde, Ne.symm hde, PMF.map, PMF.bind_bind, Function.comp_def]
    rw [PMF.bind_comm]
    congr 1; funext s; congr 1; funext r
    rw [insert_comm m hde r s]

/-- A question commutes with any program. -/
theorem comm_query_lrun (d : D) :
    ∀ q : Eff (CIface.oracle (C := ACClassical.KlPMF) D R) β, Comm (queryL d) (lrun q)
  | .pure b => (comm_pure_left b _).symm
  | @Eff.draw _ _ _ _ _ _ _ _ X _ _ _ k => by
      rw [lrun_draw]
      exact comm_bind_right (comm_draw X _).symm fun x => comm_query_lrun d (k x)
  | .ask _ e k => by
      rw [lrun_ask]
      exact comm_bind_right (comm_query d e) fun r => comm_query_lrun d (k r)

/-- **Lazy sampling commutes**: two programs against one lazily filled table, in either order. -/
theorem comm_lazy :
    ∀ (p : Eff (CIface.oracle (C := ACClassical.KlPMF) D R) α)
      (q : Eff (CIface.oracle (C := ACClassical.KlPMF) D R) β), Comm (lrun p) (lrun q)
  | .pure a, q => comm_pure_left a _
  | @Eff.draw _ _ _ _ _ _ _ _ X _ _ _ k, q => by
      rw [lrun_draw]
      exact comm_bind_left (comm_draw X _) fun x => comm_lazy (k x) q
  | .ask _ d k, q => by
      rw [lrun_ask]
      exact comm_bind_left (comm_query_lrun d q) fun r => comm_lazy (k r) q

/-- **Lazy sampling commutes**, as the `PMF` computations the code is read as, with any use of
both results and the last table. -/
theorem comm_lazy_apply (p : Eff (CIface.oracle (C := ACClassical.KlPMF) D R) α)
    (q : Eff (CIface.oracle (C := ACClassical.KlPMF) D R) β) (f : α → β → Map D R → γ) (m : Map D R) :
    (toPMF (p.lazy (I := CIface.empty) m)).bind (fun x =>
        (toPMF (q.lazy (I := CIface.empty) x.2)).bind fun y => PMF.pure (f x.1 y.1 y.2)) =
      (toPMF (q.lazy (I := CIface.empty) m)).bind (fun y =>
        (toPMF (p.lazy (I := CIface.empty) y.2)).bind fun x => PMF.pure (f x.1 y.1 x.2)) := by
  have := congrArg (PMF.map fun z : (α × β) × Map D R => f z.1.1 z.1.2 z.2) (comm_lazy p q m)
  simpa [lrun, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.map] using this

end ACSchnorr.Lazy

namespace ACClassical.KlPMF

/-- Code asking nothing, run by a handler asking nothing: the same computation, the handler's state
untouched. -/
theorem toPMF_interp_empty {T : List (RegTy KlPMF)} {α : Type}
    (h : CIface.Handler CIface.empty CIface.empty T) (e : Eff (CIface.empty (C := KlPMF)) α)
    (s : Vals T) : toPMF (e.interp h s) = (toPMF e).map (·, s) := by
  induction e with
  | pure a => simp [Eff.interp, PMF.pure_map]
  | draw X k ih => simp only [Eff.interp, toPMF_draw, ih, PMF.map_bind]
  | ask i _ _ => exact i.elim

/-- An algorithm run against a table, as code over any interface (it asks nothing), run by any
handler: the same computation, the handler's state untouched. -/
theorem toPMF_interp_lazy {D R : Type} [DecidableEq D] [Fintype R] [Nonempty R] [CanHold KlPMF D]
    [CanHold KlPMF R] {I : CIface KlPMF}
    {T : List (RegTy KlPMF)} {α : Type} (h : CIface.Handler CIface.empty I T)
    (p : Eff (CIface.oracle (C := KlPMF) D R) α) (m : Map D R) (s : Vals T) :
    toPMF ((p.lazy (I := I) m).interp h s) = (toPMF (p.lazy (I := CIface.empty) m)).map (·, s) := by
  induction p generalizing m with
  | pure a => simp [Eff.lazy, PMF.pure_map]
  | draw X k ih => simp only [Eff.lazy, Eff.interp, toPMF_draw, ih, PMF.map_bind]
  | ask i d k ih =>
    simp only [Eff.lazy]
    split
    · exact ih _ m
    · simp only [Eff.interp, toPMF_draw, ih, PMF.map_bind]

end ACClassical.KlPMF
