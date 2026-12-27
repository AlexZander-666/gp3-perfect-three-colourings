import Contract69
import Count69
import Screen69

namespace GP

variable {n : Nat} [NeZero n] {M : Mat} {e : Entry} {p : Equiv.Perm C}

theorem graph_screen (hn : 7 ≤ n) (h : Realizes n M) :
    ∃ e ∈ catalogue, InClass M e := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨R, hR, p, hp⟩ := screen hn ((graphPerfect_iff hn M f).mp hf)
  rw [← matrices, List.mem_map] at hR
  obtain ⟨e, he, rfl⟩ := hR
  exact ⟨e, he, p, hp⟩

theorem labelled_count (hn : 7 ≤ n) (he : e ∈ catalogue) (hp : Rel M e.matrix p) :
    numberOf n M = if e.period ∣ n then e.number else 0 := by
  obtain ⟨hm, _, hl, hk⟩ := all_certified e he
  rw [numberOf, Nat.card_congr (graphEquiv n hn M), Nat.card_congr (renameEquiv hp n).symm,
    count hm unique n]
  split
  next hd =>
    rw [List.filter_eq_self.mpr (by
      intro v hv
      exact decide_eq_true (by rw [hl v hv]; exact hd)), hk]
  next hd =>
    rw [List.filter_eq_nil_iff.mpr (by
      intro v hv
      simp only [hl v hv, decide_eq_true_eq]
      exact hd)]
    rfl

theorem labelled_words (hn : 7 ≤ n) (he : e ∈ catalogue) (hp : Rel M e.matrix p)
    (f : Vertex n → C) : GraphPerfect n M f ↔
    e.period ∣ n ∧ ∃ v ∈ e.bases.flatMap phases, graphWord f = rename p (spell v) := by
  obtain ⟨hm, hb, hl, _⟩ := all_certified e he
  rw [graphPerfect_iff hn, ← hb]
  constructor
  · intro hf
    obtain ⟨v, hv, hd, hw⟩ := (GP.matches hm unique n _).mp (rename_perfect hp.symm hf)
    rw [hl v hv] at hd
    exact ⟨hd, v, hv, by rw [← hw, rename_rename_symm]⟩
  · rintro ⟨hd, v, hv, hw⟩
    rw [hw, rename_iff hp]
    exact (GP.matches hm unique n _).mpr ⟨v, hv, (hl v hv).symm ▸ hd, rfl⟩

theorem classification : Classification := by
  refine ⟨all_certified, ?_⟩
  intro n inst hn M
  have pos : Realizes n M ↔ 0 < numberOf n M := by
    rw [numberOf, Nat.card_pos_iff]
    exact ⟨fun ⟨f,hf⟩ => ⟨⟨⟨f,hf⟩⟩, inferInstance⟩, fun ⟨⟨f⟩,_⟩ => ⟨f.val, f.property⟩⟩
  refine ⟨⟨?_,?_⟩, ?_, fun e he p hp => ⟨labelled_count hn he hp, labelled_words hn he hp⟩⟩
  · intro hr
    obtain ⟨e, he, p, hp⟩ := graph_screen hn hr
    have h := pos.mp hr
    rw [labelled_count hn he hp] at h
    split at h
    next hd => exact ⟨e, he, ⟨p,hp⟩, h, hd⟩
    next => exact False.elim (Nat.lt_irrefl 0 h)
  · rintro ⟨e, he, ⟨p, hp⟩, hk, hd⟩
    apply pos.mpr
    rw [labelled_count hn he hp, if_pos hd]
    exact hk
  · intro h
    exact Nat.eq_zero_of_not_pos fun hk => h (graph_screen hn (pos.mpr hk))

end GP
