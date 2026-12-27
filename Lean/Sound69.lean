import Step69
import Good69
namespace GP
theorem pick_cnt (l b x : C) : pick (cnt l b x) l b = some x := by
  revert l b x
  decide +kernel

theorem forward {M : Mat} {t : Word} (h : Local M t) (i : Int) :
    step M (state t i) = some (state t (i+1)) := by
  have ha := funext (h i).1
  have hb := funext (h i).2
  simp only [step, state, ha, hb, pick_cnt, show i+1-1 = i by omega,
    show i+1-3 = i-2 by omega, show i+1-2 = i-1 by omega, show i+1+1 = i+2 by omega,
    show i+1+2 = i+3 by omega]

def back (M : Mat) (s : St) : Option St :=
  match pick (M s.l) s.a s.w, pick (M s.w) s.z s.l with
    | some l, some u => some ⟨l,s.l,u,s.u,s.v,s.w,s.b,s.y⟩
    | _,_ => none

theorem pick_rev (l b x : C) : pick (cnt l b x) x b = some l := by
  revert l b x
  decide +kernel

theorem backward {M : Mat} {t : Word} (h : Local M t) (i : Int) :
    back M (state t (i+1)) = some (state t i) := by
  have ha := funext (h i).1
  have hb := funext (h i).2
  simp only [back, state, show i+1-1 = i by omega, show i+1-3 = i-2 by omega,
    show i+1-2 = i-1 by omega, show i+1+1 = i+2 by omega,
    show i+1+2 = i+3 by omega, ha, hb, pick_rev]

theorem unique {M : Mat} (t u : Word) (ht : Local M t) (hu : Local M u)
    (h : state t 0 = state u 0) : t = u := by
  have eq : ∀ i, state t i = state u i := by
    intro i
    induction i using Int.induction_on with
    | zero => exact h
    | succ k ih =>
      apply Option.some.inj
      rw [← forward ht, ← forward hu, ih]
    | pred k ih =>
      apply Option.some.inj
      rw [← backward ht, ← backward hu, show -(↑k : Int)-1+1 = -↑k by omega, ih]
  funext i
  exact Prod.ext (congrArg St.a (eq i)) (congrArg St.b (eq i))

theorem tri_true {f : C → Bool} (h : tri f = true) (i : C) : f i = true := by
  simp only [tri, Bool.and_eq_true] at h
  have : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases this with rfl|rfl|rfl
  · exact h.1.1
  · exact h.1.2
  · exact h.2

theorem check_state {M : Mat} {vs : List Block} (h : check M vs = true) (s : St) :
    test M vs s 13 s = true := by
  cases s with
  | mk l a u v w b y z =>
    exact tri_true (tri_true (tri_true (tri_true (tri_true (tri_true
      (tri_true (tri_true h l) a) u) v) w) b) y) z

theorem survives {M : Mat} {vs : List Block} {t : Word} (ht : Local M t)
    (s : St) (k : Nat) (i : Int) (h : test M vs s k (state t i) = true) :
    ∃ v ∈ vs, s = state (spell v) 0 := by
  induction k generalizing i with
  | zero => simpa only [test, List.any_eq_true, decide_eq_true_eq] using h
  | succ k ih =>
    rw [test, forward ht] at h
    exact ih (i+1) h

theorem sound {M : Mat} {vs : List Block} (h : check M vs = true)
    (g : vs.all (goodB M) = true) (d : (vs.map (fun v => state (spell v) 0)).Nodup) :
    Match M vs :=
  ⟨fun t ht => survives ht _ 13 0 (check_state h (state t 0)),
   fun v hv => good_sound M v (List.all_eq_true.mp g v hv), d⟩
end GP
