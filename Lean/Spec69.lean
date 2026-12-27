import Basic69
namespace GP
structure St where
  l : C
  a : C
  u : C
  v : C
  w : C
  b : C
  y : C
  z : C
  deriving DecidableEq, BEq
def state (t : Word) (i : Int) : St :=
  ⟨(t (i-1)).1,(t i).1,(t (i-3)).2,(t (i-2)).2,(t (i-1)).2,
   (t i).2,(t (i+1)).2,(t (i+2)).2⟩
abbrev Block := List (C × C)
def spell (v : Block) : Word := fun i => v[(i % (v.length : Int)).toNat]?.getD (0,0)
def Good (M : Mat) (v : Block) : Prop :=
  0 < v.length ∧ Onto (spell v) ∧ Local M (spell v) ∧
    ∀ n : Nat, Period (spell v) n ↔ v.length ∣ n
def Match (M : Mat) (vs : List Block) : Prop :=
  (∀ t, Local M t → ∃ v ∈ vs, state t 0 = state (spell v) 0) ∧
  (∀ v ∈ vs, Good M v) ∧ (vs.map (fun v => state (spell v) 0)).Nodup
end GP
