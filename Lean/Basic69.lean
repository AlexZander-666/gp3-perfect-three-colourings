import Mathlib.Data.Int.Basic
import Mathlib.Logic.Equiv.Defs

namespace GP
abbrev C := Fin 3
abbrev Mat := C → C → Nat
abbrev Word := Int → C × C
def hit (x j : C) : Nat := if x = j then 1 else 0
def cnt (x y z j : C) : Nat := hit x j + hit y j + hit z j
def Local (M : Mat) (w : Word) : Prop :=
  ∀ i : Int, (∀ j, M (w i).1 j = cnt (w (i-1)).1 (w i).2 (w (i+1)).1 j) ∧
    (∀ j, M (w i).2 j = cnt (w (i-3)).2 (w i).1 (w (i+3)).2 j)
def Onto (w : Word) : Prop := ∀ c : C, ∃ i : Int, (w i).1 = c ∨ (w i).2 = c
def Period (w : Word) (n : Nat) : Prop := ∀ i : Int, w (i+n) = w i
def Perfect (n : Nat) (M : Mat) (w : Word) : Prop := Period w n ∧ Onto w ∧ Local M w
def row (x y z : Nat) (c : C) : Nat := if c = 0 then x else if c = 1 then y else z
def mat (x y z : C → Nat) (c : C) := if c = 0 then x else if c = 1 then y else z
def reps : List Mat := [
  mat (row 2 1 0) (row 1 1 1) (row 0 1 2),
  mat (row 2 1 0) (row 1 1 1) (row 0 2 1),
  mat (row 2 1 0) (row 1 1 1) (row 0 3 0),
  mat (row 1 2 0) (row 1 1 1) (row 0 2 1),
  mat (row 1 2 0) (row 1 1 1) (row 0 3 0),
  mat (row 0 3 0) (row 1 1 1) (row 0 3 0),
  mat (row 2 1 0) (row 1 0 2) (row 0 1 2),
  mat (row 2 1 0) (row 1 0 2) (row 0 2 1),
  mat (row 2 1 0) (row 1 0 2) (row 0 3 0),
  mat (row 1 2 0) (row 1 0 2) (row 0 1 2),
  mat (row 1 2 0) (row 1 0 2) (row 0 2 1),
  mat (row 1 2 0) (row 1 0 2) (row 0 3 0),
  mat (row 0 3 0) (row 1 0 2) (row 0 1 2),
  mat (row 0 3 0) (row 1 0 2) (row 0 2 1),
  mat (row 0 3 0) (row 1 0 2) (row 0 3 0),
  mat (row 1 1 1) (row 1 1 1) (row 1 1 1),
  mat (row 0 1 2) (row 1 1 1) (row 2 1 0),
  mat (row 0 1 2) (row 1 0 2) (row 1 1 1)]
def Rel (M R : Mat) (p : Equiv.Perm C) : Prop := ∀ i j, R i j = M (p i) (p j)
end GP
