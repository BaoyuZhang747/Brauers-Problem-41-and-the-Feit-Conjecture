import Feit.ConductorWidthCodeSimplex

/-! # Simplex codes repeated to every admissible length -/
noncomputable section
namespace Feit.ConductorWidth.Code

private theorem exists_surjective_fin (I : Type*) [Fintype I] [Nonempty I]
    (t : ℕ) (ht : Fintype.card I ≤ t) : ∃ σ : Fin t → I, Function.Surjective σ := by
  classical
  let σ : Fin t → I := fun j =>
    (Fintype.equivFin I).symm ⟨j.val % Fintype.card I, Nat.mod_lt _ Fintype.card_pos⟩
  refine ⟨σ, fun i => ?_⟩
  let j := Fintype.equivFin I i
  refine ⟨⟨j.val, lt_of_lt_of_le j.isLt ht⟩, ?_⟩
  simp [σ, j, Nat.mod_eq_of_lt (Fintype.equivFin I i).isLt]

theorem exists_fullSupport_code_width_finrank (k t : ℕ) (hk : 0 < k)
    (ht : 2 ^ k - 1 ≤ t) :
    ∃ B : Submodule F₂ (Fin t → F₂),
      FullSupport B ∧ coveringDimension B = k ∧ Module.finrank F₂ B = k := by
  let V := Fin k → F₂
  have hdim : Module.finrank F₂ V = k := by simp [V]
  have hcard : Fintype.card (NonzeroDual V) = 2 ^ k - 1 := by
    rw [simplex_length V, hdim]
  have hp : 0 < Fintype.card (NonzeroDual V) := by
    rw [hcard]
    have hpow : 1 < 2 ^ k := one_lt_pow₀ (by decide) hk.ne'
    omega
  letI : Nonempty (NonzeroDual V) := Fintype.card_pos_iff.mp hp
  obtain ⟨σ, hσ⟩ := exists_surjective_fin (NonzeroDual V) t (hcard.symm ▸ ht)
  refine ⟨repeated (simplex V) σ, ?_⟩
  simpa [hdim] using repeated_simplex_properties V σ hσ

end Feit.ConductorWidth.Code
