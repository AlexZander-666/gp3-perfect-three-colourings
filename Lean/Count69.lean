import Spec69
import Mathlib.Data.List.NodupEquivFin
import Mathlib.SetTheory.Cardinal.Finite

namespace GP

variable {M : Mat} {vs : List Block} (h : Match M vs)
  (uniq : ∀ t u, Local M t → Local M u → state t 0 = state u 0 → t = u) (n : Nat)

include h uniq

theorem «matches» (t : Word) :
    Perfect n M t ↔ ∃ v ∈ vs, v.length ∣ n ∧ t = spell v := by
  constructor
  · rintro ⟨hp, _, hl⟩
    obtain ⟨v, hv, he⟩ := h.1 t hl
    obtain ⟨_, _, hlv, hper⟩ := h.2.1 v hv
    have ht := uniq t _ hl hlv he
    exact ⟨v, hv, (hper n).mp (ht ▸ hp), ht⟩
  · rintro ⟨v, hv, hd, rfl⟩
    obtain ⟨_, ho, hl, hper⟩ := h.2.1 v hv
    exact ⟨(hper n).mpr hd, ho, hl⟩

/-- The surviving entries index the labeled words bijectively, including the empty case. -/
private noncomputable def solutionEquiv :
    Fin ((vs.filter fun v ↦ decide (v.length ∣ n)).map spell).length ≃
      {t // Perfect n M t} := by
  classical
  let ws := (vs.filter fun v ↦ decide (v.length ∣ n)).map spell
  have nd : ws.Nodup := by
    apply List.Nodup.of_map (fun t ↦ state t 0)
    unfold ws
    rw [List.map_map]
    exact List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) h.2.2
  refine (List.Nodup.getEquiv ws nd).trans (Equiv.subtypeEquivRight ?_)
  intro t
  rw [GP.matches h uniq n t]
  simp only [ws, List.mem_map, List.mem_filter, decide_eq_true_eq, and_assoc]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ eq_comm

theorem finite_solutions : Finite {t // Perfect n M t} :=
  Finite.of_equiv _ (solutionEquiv h uniq n)

theorem count :
    Nat.card {t // Perfect n M t} = (vs.filter fun v ↦ decide (v.length ∣ n)).length := by
  rw [Nat.card_congr (solutionEquiv h uniq n).symm, Nat.card_fin, List.length_map]

end GP
