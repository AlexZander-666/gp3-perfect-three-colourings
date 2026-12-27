import Spec69

namespace GP

private def palette : List C := [0, 1, 2]

private theorem mem_palette (c : C) : c ∈ palette := by
  revert c
  decide

private def rowsB (M : Mat) (w : Word) (i : Int) (j : C) : Bool :=
  decide (M (w i).1 j = cnt (w (i-1)).1 (w i).2 (w (i+1)).1 j ∧
    M (w i).2 j = cnt (w (i-3)).2 (w i).1 (w (i+3)).2 j)

/-- Check both vertex rows at each residue, all three colors, and every nonzero shift. -/
def goodB (M : Mat) (v : Block) : Bool :=
  let w := spell v
  let indices := List.range v.length
  decide (0 < v.length) &&
    (palette.all fun c ↦ indices.any fun i ↦ decide ((w i).1 = c ∨ (w i).2 = c)) &&
    (indices.all fun i ↦ palette.all (rowsB M w i)) &&
    (indices.all fun d ↦ decide (d = 0) ||
      indices.any fun i ↦ decide (w ((i : Int) + d) ≠ w i))

private theorem shift_mod (v : Block) (i : Int) (n : Nat) :
    spell v (i + (↑(n % v.length) : Int)) = spell v (i + n) := by
  unfold spell
  rw [Int.natCast_emod, Int.add_emod_emod]

theorem good_sound (M : Mat) (v : Block) (h : goodB M v = true) : Good M v := by
  simp only [goodB, rowsB, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hpos, colors⟩, rows⟩, shifts⟩ := h
  refine ⟨hpos, ?_, ?_, ?_⟩
  · intro c
    obtain ⟨i, _, hi⟩ := colors c (mem_palette c)
    exact ⟨i, hi⟩
  · intro i
    have hp : 0 < (v.length : Int) := Int.ofNat_lt.mpr hpos
    have hn := Int.emod_nonneg i (Int.ne_of_gt hp)
    have hl := (Int.toNat_lt hn).mpr (Int.emod_lt_of_pos i hp)
    have hr := rows _ hl
    rw [Int.toNat_of_nonneg hn] at hr
    simp only [spell, Int.emod_emod, Int.emod_add_emod, Int.emod_sub_emod] at hr
    exact ⟨fun j ↦ (hr j (mem_palette j)).1, fun j ↦ (hr j (mem_palette j)).2⟩
  · intro n
    rw [Nat.dvd_iff_mod_eq_zero]
    constructor
    · intro per
      rcases shifts (n % v.length) (Nat.mod_lt n hpos) with h0 | ⟨i, _, hne⟩
      · exact h0
      · exact (hne ((shift_mod v i n).trans (per i))).elim
    · intro h0 i
      rw [← shift_mod v i n, h0, Int.natCast_zero, Int.add_zero]

end GP
