import Basic69

namespace GP
namespace Screening

/-- Each colour names one of the three rows. -/
theorem casesC (x : C) : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide

def rows : List (C → Nat) :=
  [row 3 0 0, row 2 1 0, row 2 0 1, row 1 2 0, row 1 1 1,
   row 1 0 2, row 0 3 0, row 0 2 1, row 0 1 2, row 0 0 3]

def permMap (x y z i : C) : C := if i = 0 then x else if i = 1 then y else z

def perm (x y z u v w : C)
    (hl : ∀ i, permMap u v w (permMap x y z i) = i)
    (hr : ∀ i, permMap x y z (permMap u v w i) = i) : Equiv.Perm C :=
  ⟨permMap x y z, permMap u v w, hl, hr⟩

def perms : List (Equiv.Perm C) :=
  [perm 0 1 2 0 1 2 (by decide) (by decide),
   perm 0 2 1 0 2 1 (by decide) (by decide),
   perm 1 0 2 1 0 2 (by decide) (by decide),
   perm 1 2 0 2 0 1 (by decide) (by decide),
   perm 2 0 1 1 2 0 (by decide) (by decide),
   perm 2 1 0 2 1 0 (by decide) (by decide)]

def support (M : Mat) : Prop :=
  (M 0 1 = 0 ↔ M 1 0 = 0) ∧ (M 1 2 = 0 ↔ M 2 1 = 0) ∧
  (M 2 0 = 0 ↔ M 0 2 = 0)

def linked (M : Mat) : Prop := M 0 0 ≠ 3 ∧ M 1 1 ≠ 3 ∧ M 2 2 ≠ 3

def admissible (M : Mat) : Prop :=
  support M ∧ linked M ∧
  M 0 1 * M 1 2 * M 2 0 = M 1 0 * M 2 1 * M 0 2

instance (M : Mat) : Decidable (support M) := by unfold support; infer_instance
instance (M : Mat) : Decidable (linked M) := by unfold linked; infer_instance
instance (M : Mat) : Decidable (admissible M) := by unfold admissible; infer_instance

def covered (M : Mat) : Bool :=
  reps.any fun R ↦ perms.any fun p ↦ decide (∀ i j : C, R i j = M (p i) (p j))

theorem cnt_mem (x y z : C) : cnt x y z ∈ rows := by
  have h : ∀ x y z : C, (rows.any fun r ↦ decide (∀ j, cnt x y z j = r j)) = true := by
    decide +kernel
  obtain ⟨r, hr, he⟩ := List.any_eq_true.mp (h x y z)
  exact (funext (of_decide_eq_true he) : cnt x y z = r).symm ▸ hr

/-- Number of labelled row triples surviving a given test. -/
def surviving (test : Mat → Bool) : Nat :=
  let add (f : (C → Nat) → Nat) := rows.foldr (fun a k ↦ f a + k) 0
  add fun a ↦ add fun b ↦ (rows.filter fun c ↦ test (mat a b c)).length

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem screen_counts :
    surviving (fun _ ↦ true) = 1000 ∧
    surviving (fun M ↦ decide (support M)) = 136 ∧
    surviving (fun M ↦ decide (support M ∧ linked M)) = 108 ∧
    surviving (fun M ↦ decide (admissible M)) = 88 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem table :
    (rows.all fun a ↦ rows.all fun b ↦ rows.all fun c ↦
      !decide (admissible (mat a b c)) || covered (mat a b c)) = true := by
  decide +kernel

theorem covered_of_admissible {M : Mat} (hm : ∀ i, M i ∈ rows) (h : admissible M) :
    ∃ R ∈ reps, ∃ p : Equiv.Perm C, Rel M R p := by
  have e : mat (M 0) (M 1) (M 2) = M := by
    funext i
    rcases casesC i with rfl | rfl | rfl <;> rfl
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp table
    _ (hm 0)) _ (hm 1)) _ (hm 2)
  simp only [e, h, decide_true, Bool.not_true, Bool.false_or] at t
  obtain ⟨R, hR, ht⟩ := List.any_eq_true.mp t
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp ht
  exact ⟨R, hR, p, by unfold Rel; exact of_decide_eq_true hp⟩

theorem rows_of_local {w : Word} {M : Mat} (ho : Onto w) (hl : Local M w) (x : C) :
    M x ∈ rows := by
  obtain ⟨i, h | h⟩ := ho x
  · rw [← h, funext (hl i).1]
    exact cnt_mem _ _ _
  · rw [← h, funext (hl i).2]
    exact cnt_mem _ _ _

theorem cnt_three (x y z c : C) : cnt x y z c = 3 → x = c ∧ y = c ∧ z = c := by
  revert x y z c
  decide

/-- A diagonal 3 propagates one colour along all outer edges and spokes. -/
theorem no_isolated {w : Word} {M : Mat} (ho : Onto w) (hl : Local M w) (x : C) :
    M x x ≠ 3 := by
  intro hd
  have step (i : Int) (hi : (w i).1 = x) :
      (w (i-1)).1 = x ∧ (w i).2 = x ∧ (w (i+1)).1 = x := by
    apply cnt_three
    rw [← (hl i).1 x, hi, hd]
  obtain ⟨i, hi⟩ := ho x
  have ha : (w i).1 = x := by
    rcases hi with h | h
    · exact h
    · exact (cnt_three _ _ _ x (by rw [← (hl i).2 x, h, hd])).2.1
  have every (k : Int) : (w (i+k)).1 = x := by
    induction k using Int.induction_on with
    | zero => simpa using ha
    | succ j hj =>
      rw [← Int.add_assoc]
      exact (step _ hj).2.2
    | pred j hj =>
      rw [← Int.add_sub_assoc]
      exact (step _ hj).1
  have single (c : C) : c = x := by
    obtain ⟨j, hj⟩ := ho c
    have h := every (j-i)
    rw [show i + (j-i) = j by omega] at h
    rcases hj with ha' | hb'
    · exact ha'.symm.trans h
    · exact hb'.symm.trans (step j h).2.1
  exact (by decide : (0 : C) ≠ 1) ((single 0).trans (single 1).symm)

/-- Sum from i through i+n-1 on integer indices. -/
def total (f : Int → Nat) (i : Int) : Nat → Nat
  | 0 => 0
  | n+1 => f i + total f (i+1) n

theorem total_end (f : Int → Nat) (i : Int) (n : Nat) :
    total f i (n+1) = total f i n + f (i+n) := by
  induction n generalizing i with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih, total, Nat.add_assoc,
      show i + 1 + n = i + (↑(n+1 : Nat) : Int) by omega]

theorem total_shift {n : Nat} {f : Int → Nat} (hf : ∀ i, f (i+n) = f i) (k : Int) :
    total f k n = total f 0 n := by
  have step (i : Int) : total f (i+1) n = total f i n := by
    apply Nat.add_left_cancel (n := f i)
    rw [← total, total_end, hf, Nat.add_comm]
  induction k using Int.induction_on with
  | zero => rfl
  | succ j hj => exact (step _).trans hj
  | pred j hj =>
    rw [← step (-(j : Int) - 1), show -(j : Int) - 1 + 1 = -j by omega, hj]

theorem total_add (f g : Int → Nat) (i : Int) (n : Nat) :
    total (fun j ↦ f j + g j) i n = total f i n + total g i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [total, ih, total, total]; omega

theorem total_mul (f : Int → Nat) (k : Nat) (i : Int) (n : Nat) :
    total f i n * k = total (fun j ↦ f j * k) i n := by
  induction n generalizing i with
  | zero => simp [total]
  | succ n ih => rw [total, total, Nat.add_mul, ih]

theorem total_translate (f : Int → Nat) (k i : Int) (n : Nat) :
    total (fun j ↦ f (j+k)) i n = total f (i+k) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih, show i + 1 + k = i+k + 1 by omega]

def count (n : Nat) (w : Word) (x : C) : Nat :=
  total (fun i ↦ hit (w i).1 x + hit (w i).2 x) 0 n

theorem count_pos {n : Nat} {w : Word} (hn : 7 ≤ n) (hw : Period w n) (ho : Onto w)
    (x : C) : 0 < count n w x := by
  obtain ⟨i, hi⟩ := ho x
  unfold count
  rw [← total_shift (f := fun j ↦ hit (w j).1 x + hit (w j).2 x)
    (n := n) (by intro j; rw [hw j]) i]
  cases n with
  | zero => omega
  | succ n =>
    rw [total]
    rcases hi with h | h <;> simp [h, hit] <;> omega

def edge (n : Nat) (a b : Int → C) (s : Int) (x y : C) : Nat :=
  total (fun i ↦ hit (a i) x * hit (b (i+s)) y) 0 n

theorem reverse_edge {n : Nat} {a b : Int → C}
    (ha : ∀ i, a (i+n) = a i) (hb : ∀ i, b (i+n) = b i) (s : Int) (x y : C) :
    edge n a b s x y = edge n b a (-s) y x := by
  let f := fun i ↦ hit (a i) x * hit (b (i+s)) y
  have hf (i : Int) : f (i+n) = f i := by
    dsimp [f]
    rw [ha, show i + n + s = i+s+n by omega, hb]
  calc
    _ = total f (0 + -s) n := (total_shift hf _).symm
    _ = total (fun i ↦ f (i + -s)) 0 n := (total_translate f _ _ _).symm
    _ = edge n b a (-s) y x := by
      unfold edge
      congr 1
      funext i
      dsimp [f]
      rw [show i + -s + s = i by omega, Nat.mul_comm]

theorem layer (n : Nat) (M : Mat) (a b : Int → C) (s : Int) (x y : C)
    (hl : ∀ i, M (a i) y = cnt (a (i-s)) (b i) (a (i+s)) y) :
    total (fun i ↦ hit (a i) x) 0 n * M x y =
      edge n a a (-s) x y + edge n a b 0 x y + edge n a a s x y := by
  unfold edge
  rw [total_mul, ← total_add, ← total_add]
  congr 1
  funext i
  by_cases hx : a i = x
  · rw [← hx, hl i]
    simp [cnt, hit, Int.sub_eq_add_neg]
  · simp [hit, hx]

/-- Count each of the two outer, two inner and two spoke orientations. -/
theorem balance {n : Nat} {M : Mat} {w : Word} (hw : Period w n) (hl : Local M w)
    (x y : C) : count n w x * M x y = count n w y * M y x := by
  let a := fun i ↦ (w i).1
  let b := fun i ↦ (w i).2
  have ha (i : Int) : a (i+n) = a i := congrArg Prod.fst (hw i)
  have hb (i : Int) : b (i+n) = b i := congrArg Prod.snd (hw i)
  have expand (x y : C) : count n w x * M x y =
      (edge n a a (-1) x y + edge n a b 0 x y + edge n a a 1 x y) +
      (edge n b b (-3) x y + edge n b a 0 x y + edge n b b 3 x y) := by
    unfold count
    rw [total_add, Nat.add_mul, layer n M a b 1 x y (fun i ↦ (hl i).1 y),
      layer n M b a 3 x y (fun i ↦ (hl i).2 y)]
  rw [expand, expand, reverse_edge ha ha (-1) x y, reverse_edge ha hb 0 x y,
    reverse_edge ha ha 1 x y, reverse_edge hb hb (-3) x y,
    reverse_edge hb ha 0 x y, reverse_edge hb hb 3 x y]
  simp only [Int.neg_neg, Int.neg_zero]
  omega

theorem admissible_of_perfect {n : Nat} {M : Mat} {w : Word} (hn : 7 ≤ n)
    (h : Perfect n M w) : admissible M := by
  obtain ⟨hw, ho, hl⟩ := h
  have hp := count_pos hn hw ho
  have hb := balance hw hl
  have hs (x y : C) : M x y = 0 ↔ M y x = 0 := by
    have e := congrArg (fun t ↦ t = 0) (hb x y)
    simpa only [Nat.mul_eq_zero, Nat.ne_of_gt (hp x), Nat.ne_of_gt (hp y),
      false_or] using Iff.of_eq e
  refine ⟨⟨hs 0 1, hs 1 2, hs 2 0⟩,
    ⟨no_isolated ho hl 0, no_isolated ho hl 1, no_isolated ho hl 2⟩, ?_⟩
  apply Nat.mul_left_cancel (Nat.mul_pos (Nat.mul_pos (hp 0) (hp 1)) (hp 2))
  calc
    _ = (count n w 0 * M 0 1) * (count n w 1 * M 1 2) * (count n w 2 * M 2 0) := by
      ac_rfl
    _ = _ := by
      rw [hb 0 1, hb 1 2, hb 2 0]
      ac_rfl

end Screening

/-- Every perfect three-colouring has a matrix among the eighteen representatives,
up to one permutation applied to both indices. -/
theorem screen {n : Nat} {M : Mat} {w : Word} (hn : 7 ≤ n) (h : Perfect n M w) :
    ∃ R ∈ reps, ∃ p : Equiv.Perm C, Rel M R p :=
  Screening.covered_of_admissible (Screening.rows_of_local h.2.1 h.2.2)
    (Screening.admissible_of_perfect hn h)

end GP
