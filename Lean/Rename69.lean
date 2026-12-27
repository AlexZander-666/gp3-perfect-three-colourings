import Basic69

namespace GP

/-- Relabel both layers by the same permutation, preserving each vertex index. -/
def rename (p : Equiv.Perm C) (t : Word) : Word :=
  fun i ↦ (p (t i).1, p (t i).2)

theorem rename_symm_rename (p : Equiv.Perm C) (t : Word) : rename p.symm (rename p t) = t := by
  funext i
  simp [rename]

theorem rename_rename_symm (p : Equiv.Perm C) (t : Word) : rename p (rename p.symm t) = t := by
  funext i
  simp [rename]

theorem Rel.symm {M R : Mat} {p : Equiv.Perm C} (h : Rel M R p) : Rel R M p.symm := by
  intro i j
  rw [h, p.apply_symm_apply, p.apply_symm_apply]

theorem cnt_rename (p : Equiv.Perm C) (x y z j : C) :
    cnt (p x) (p y) (p z) (p j) = cnt x y z j := by
  simp [cnt, hit]

theorem rename_perfect {M R : Mat} {p : Equiv.Perm C} (h : Rel M R p)
    {n : Nat} {t : Word} (ht : Perfect n R t) : Perfect n M (rename p t) := by
  obtain ⟨hp, ho, hl⟩ := ht
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [rename, hp i]
  · intro c
    obtain ⟨d, rfl⟩ := p.surjective c
    obtain ⟨i, hi⟩ := ho d
    exact ⟨i, hi.imp (congrArg p) (congrArg p)⟩
  · intro i
    constructor
    · intro c
      obtain ⟨d, rfl⟩ := p.surjective c
      simp only [rename, cnt_rename, ← h _ d, (hl i).1]
    · intro c
      obtain ⟨d, rfl⟩ := p.surjective c
      simp only [rename, cnt_rename, ← h _ d, (hl i).2]

theorem rename_iff {M R : Mat} {p : Equiv.Perm C} (h : Rel M R p) (n : Nat) (t : Word) :
    Perfect n M (rename p t) ↔ Perfect n R t := by
  refine ⟨fun ht ↦ ?_, rename_perfect h⟩
  simpa only [rename_symm_rename] using rename_perfect h.symm ht

/-- With a fixed relabelling, colourings correspond one for one, including their origins. -/
def renameEquiv {M R : Mat} {p : Equiv.Perm C} (h : Rel M R p) (n : Nat) :
    {t // Perfect n R t} ≃ {t // Perfect n M t} where
  toFun t := ⟨rename p t.val, rename_perfect h t.property⟩
  invFun t := ⟨rename p.symm t.val, rename_perfect h.symm t.property⟩
  left_inv t := Subtype.ext (rename_symm_rename p t.val)
  right_inv t := Subtype.ext (rename_rename_symm p t.val)

end GP
