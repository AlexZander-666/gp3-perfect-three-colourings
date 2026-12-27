import Graph69
import Catalogue69
import Rename69
import Mathlib.SetTheory.Cardinal.Finite

namespace GP

def InClass (M : Mat) (e : Entry) : Prop := ∃ p : Equiv.Perm C, Rel M e.matrix p

def Realizes (n : Nat) [NeZero n] (M : Mat) : Prop :=
  ∃ f : Vertex n → C, GraphPerfect n M f

noncomputable def numberOf (n : Nat) [NeZero n] (M : Mat) : Nat := Nat.card { f // GraphPerfect n M f }

/-- The complete table for labelled vertices and fixed colours. -/
def Classification : Prop :=
  (∀ e ∈ catalogue, Certified e) ∧
  ∀ (n : Nat) [NeZero n], 7 ≤ n → ∀ M : Mat,
    (Realizes n M ↔ ∃ e ∈ catalogue, InClass M e ∧ 0 < e.number ∧ e.period ∣ n) ∧
    ((¬ ∃ e ∈ catalogue, InClass M e) → numberOf n M = 0) ∧
    ∀ e ∈ catalogue, ∀ p : Equiv.Perm C, Rel M e.matrix p →
      numberOf n M = (if e.period ∣ n then e.number else 0) ∧
      ∀ f : Vertex n → C, GraphPerfect n M f ↔
        e.period ∣ n ∧ ∃ v ∈ e.bases.flatMap phases, graphWord f = rename p (spell v)

end GP
