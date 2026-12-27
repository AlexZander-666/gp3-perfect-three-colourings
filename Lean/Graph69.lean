import Basic69
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Ring.Periodic

/-!
The labelled step-three generalized Petersen graph and its exact periodic-word model.
The outer vertices have tag false, the inner vertices tag true.
-/

namespace GP

abbrev Vertex (n : Nat) := Bool × ZMod n

def step69 (b : Bool) : Nat := if b then 3 else 1

variable {n : Nat}

def back69 (v : Vertex n) : Vertex n := (v.1, v.2 - (step69 v.1 : ZMod n))
def spoke69 (v : Vertex n) : Vertex n := (!v.1, v.2)
def next69 (v : Vertex n) : Vertex n := (v.1, v.2 + (step69 v.1 : ZMod n))

/-- Neighbors are a set of vertices, with each vertex counted once. -/
def neighbors (v : Vertex n) : Finset (Vertex n) :=
  {back69 v, spoke69 v, next69 v}

def GraphPerfect (n : Nat) [NeZero n] (M : Mat) (f : Bool × ZMod n → C) : Prop :=
  Function.Surjective f ∧
    ∀ v j, M (f v) j = ((neighbors v).filter fun u ↦ f u = j).card

theorem neighbors_outer (i : ZMod n) :
    neighbors (false, i) = {(false, i - 1), (true, i), (false, i + 1)} := by
  simp [neighbors, back69, spoke69, next69, step69]

theorem neighbors_inner (i : ZMod n) :
    neighbors (true, i) = {(true, i - 3), (false, i), (true, i + 3)} := by
  simp [neighbors, back69, spoke69, next69, step69]

theorem neighbors_symm {v u : Vertex n} (h : u ∈ neighbors v) : v ∈ neighbors u := by
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with rfl | rfl | rfl
  · exact Or.inr (Or.inr (by simp [next69, back69]))
  · exact Or.inr (Or.inl (by simp [spoke69]))
  · exact Or.inl (by simp [back69, next69])

private theorem step69_ne (hn : 7 ≤ n) (b : Bool) :
    (step69 b : ZMod n) ≠ 0 ∧ (step69 b : ZMod n) + (step69 b : ZMod n) ≠ 0 := by
  rw [← Nat.cast_add, Ne, Ne, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
  cases b <;> constructor <;> apply Nat.not_dvd_of_pos_of_lt <;> simp [step69] <;> omega

theorem neighbors_irrefl (hn : 7 ≤ n) (v : Vertex n) : v ∉ neighbors v := by
  have h := (step69_ne hn v.1).1
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton]
  rintro (hb | hs | hf)
  · exact h (sub_eq_self.mp (congrArg Prod.snd hb.symm))
  · have := congrArg Prod.fst hs
    simp [spoke69] at this
  · exact h (add_eq_left.mp (congrArg Prod.snd hf.symm))

theorem neighbors_distinct (hn : 7 ≤ n) (v : Vertex n) :
    back69 v ≠ spoke69 v ∧ back69 v ≠ next69 v ∧ spoke69 v ≠ next69 v := by
  refine ⟨by simp [back69, spoke69], ?_, by simp [spoke69, next69]⟩
  intro h
  have he : v.2 - (step69 v.1 : ZMod n) = v.2 + (step69 v.1 : ZMod n) :=
    congrArg Prod.snd h
  rw [sub_eq_add_neg] at he
  exact (step69_ne hn v.1).2 (neg_eq_iff_add_eq_zero.mp (add_left_cancel he))

theorem neighbors_card (hn : 7 ≤ n) (v : Vertex n) : (neighbors v).card = 3 := by
  obtain ⟨hab, hac, hbc⟩ := neighbors_distinct hn v
  simp [neighbors, hab, hac, hbc]

private theorem count_insert69 {α : Type} [DecidableEq α] (a : α) (s : Finset α)
    (ha : a ∉ s) (f : α → C) (j : C) :
    ((insert a s).filter fun u ↦ f u = j).card =
      ((s.filter fun u ↦ f u = j).card + hit (f a) j) := by
  have ha' : a ∉ s.filter (fun u ↦ f u = j) := fun h ↦ ha (Finset.mem_filter.mp h).1
  by_cases h : f a = j <;> simp [Finset.filter_insert, hit, h, ha']

theorem count_neighbors (hn : 7 ≤ n) (v : Vertex n) (f : Vertex n → C) (j : C) :
    ((neighbors v).filter fun u ↦ f u = j).card =
      cnt (f (back69 v)) (f (spoke69 v)) (f (next69 v)) j := by
  obtain ⟨hab, hac, hbc⟩ := neighbors_distinct hn v
  unfold neighbors cnt
  rw [count_insert69 _ _ (by simp [hab, hac]), count_insert69 _ _ (by simp [hbc])]
  rw [show ({next69 v} : Finset _) = insert (next69 v) ∅ from rfl,
    count_insert69 _ _ (by simp)]
  simp only [Finset.filter_empty, Finset.card_empty, zero_add]
  omega

/-- Read both layers at the same integer index. -/
def graphWord (f : Vertex n → C) : Word := fun i ↦ (f (false, i), f (true, i))

theorem graphWord_period (f : Vertex n → C) : Period (graphWord f) n := by
  intro i
  simp [graphWord]

theorem graphWord_onto (f : Vertex n → C) : Onto (graphWord f) ↔ Function.Surjective f := by
  constructor
  · intro h c
    obtain ⟨i, h | h⟩ := h c
    · exact ⟨(false, i), h⟩
    · exact ⟨(true, i), h⟩
  · intro h c
    obtain ⟨⟨b, x⟩, hx⟩ := h c
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x
    cases b
    · exact ⟨i, Or.inl hx⟩
    · exact ⟨i, Or.inr hx⟩

theorem graphWord_local (hn : 7 ≤ n) (M : Mat) (f : Vertex n → C) :
    Local M (graphWord f) ↔
      ∀ v j, M (f v) j = ((neighbors v).filter fun u ↦ f u = j).card := by
  simp only [count_neighbors hn, Local]
  constructor
  · rintro h ⟨b, x⟩ j
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x
    cases b
    · simpa [graphWord, back69, spoke69, next69, step69] using (h i).1 j
    · simpa [graphWord, back69, spoke69, next69, step69] using (h i).2 j
  · intro h i
    constructor
    · simpa [graphWord, back69, spoke69, next69, step69] using h (false, i)
    · simpa [graphWord, back69, spoke69, next69, step69] using h (true, i)

variable [NeZero n]

theorem graphPerfect_iff (hn : 7 ≤ n) (M : Mat) (f : Vertex n → C) :
    GraphPerfect n M f ↔ Perfect n M (graphWord f) := by
  rw [Perfect, graphWord_onto, graphWord_local hn]
  exact ⟨fun h ↦ ⟨graphWord_period f, h⟩, fun h ↦ h.2⟩

/-- Evaluate the word on the least nonnegative representatives. -/
def wordGraph (n : Nat) [NeZero n] (w : Word) (v : Vertex n) : C :=
  if v.1 then (w v.2.val).2 else (w v.2.val).1

theorem wordGraph_graphWord (f : Vertex n → C) : wordGraph n (graphWord f) = f := by
  funext ⟨b, x⟩
  cases b <;> simp [wordGraph, graphWord]

theorem graphWord_wordGraph {w : Word} (hw : Period w n) :
    graphWord (wordGraph n w) = w := by
  funext i
  let a : Int := (i : ZMod n).val
  have h : (a : ZMod n) = (i : ZMod n) := by simp [a]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a i n).mp h
  have hp : Function.Periodic w (n : Int) := hw
  have ha : a + k * (n : Int) = i := by rw [mul_comm, ← hk, add_sub_cancel]
  change ((w a).1, (w a).2) = w i
  exact (hp.int_mul k a).symm.trans (congrArg w ha)

/-- Bijection preserving all vertex labels and color names, with no phase quotient. -/
def graphEquiv (n : Nat) [NeZero n] (hn : 7 ≤ n) (M : Mat) :
    {f // GraphPerfect n M f} ≃ {w // Perfect n M w} where
  toFun f := ⟨graphWord f.val, (graphPerfect_iff hn M _).mp f.property⟩
  invFun w := ⟨wordGraph n w.val, (graphPerfect_iff hn M _).mpr (by
    rw [graphWord_wordGraph w.property.1]
    exact w.property)⟩
  left_inv f := Subtype.ext (wordGraph_graphWord f.val)
  right_inv w := Subtype.ext (graphWord_wordGraph w.property.1)

theorem graphEquiv_apply (hn : 7 ≤ n) (M : Mat) (f : {f // GraphPerfect n M f}) (i : Int) :
    (graphEquiv n hn M f).val i = (f.val (false, i), f.val (true, i)) := rfl

theorem graphEquiv_symm_apply (hn : 7 ≤ n) (M : Mat) (w : {w // Perfect n M w}) (i : Int) :
    ((graphEquiv n hn M).symm w).val (false, i) = (w.val i).1 ∧
    ((graphEquiv n hn M).symm w).val (true, i) = (w.val i).2 := by
  have h := graphEquiv_apply hn M ((graphEquiv n hn M).symm w) i
  rw [Equiv.apply_symm_apply] at h
  exact ⟨congrArg Prod.fst h.symm, congrArg Prod.snd h.symm⟩

end GP
