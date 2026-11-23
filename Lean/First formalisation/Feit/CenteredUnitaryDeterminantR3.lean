import Feit.CenteredUnitaryScalarCentralizerR3
import Feit.CenteredCentralizerDeterminantR3

/-! The actual determinant on the signed unitary scalar centralizer lands
in the genuine norm-one subgroup. Its image is computed from the proved
matrix parametrization and literal block lengths, not an assumed torus image. -/

noncomputable section
namespace Feit.CenteredUnitaryDeterminantR3
open CenteredUnitaryScalarCentralizerR3 CenteredCentralizerDeterminantR3
open CenteredInvertibleCentralizerR3 WeightedPowerImageR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

theorem unitDet_normOneScalarHom (c : S → normOneUnits F K hquad) :
    unitDet lengths (normOneScalarHom F K hquad lengths c) =
      (weightedProduct lengths c : normOneUnits F K hquad).val := by
  change unitDet lengths (scalarUnitHom lengths (forgetNormOne F K hquad c)) = _
  rw [unitDet_scalarUnitHom]
  change (∏ s, (c s).val ^ lengths s) = (∏ s, c s ^ lengths s).val
  simpa only [map_pow, Subgroup.subtype_apply] using
    (map_prod (normOneUnits F K hquad).subtype (fun s => c s ^ lengths s) Finset.univ).symm

theorem unitDet_mem_normOneUnits (hp : ∀ s, 0 < lengths s)
    (u : unitaryCentralizer F K hquad lengths) :
    unitDet lengths u.val ∈ normOneUnits F K hquad := by
  obtain ⟨c, hc⟩ := exists_normOne_scalars F K hquad lengths hp u
  rw [← hc, unitDet_normOneScalarHom]
  exact (weightedProduct lengths c).property

/-- The literal matrix determinant, with its actual norm-one codomain. -/
def determinantHom (hp : ∀ s, 0 < lengths s) :
    unitaryCentralizer F K hquad lengths →* normOneUnits F K hquad :=
  ((unitDet lengths).comp (unitaryCentralizer F K hquad lengths).subtype).codRestrict _
    (unitDet_mem_normOneUnits F K hquad lengths hp)

@[simp] theorem determinantHom_val (hp : ∀ s, 0 < lengths s)
    (u : unitaryCentralizer F K hquad lengths) :
    (determinantHom F K hquad lengths hp u).val = unitDet lengths u.val := rfl

@[simp] theorem determinantHom_matrix_value (hp : ∀ s, 0 < lengths s)
    (u : unitaryCentralizer F K hquad lengths) :
    ((determinantHom F K hquad lengths hp u).val : K) = u.val.val.det := rfl

theorem determinantHom_coordinates (hp : ∀ s, 0 < lengths s)
    (c : S → normOneUnits F K hquad) :
    determinantHom F K hquad lengths hp (centralizerEquiv F K hquad lengths hp c) =
      weightedProduct lengths c := by
  apply Subtype.ext
  exact unitDet_normOneScalarHom F K hquad lengths c

theorem determinant_image_iff (hp : ∀ s, 0 < lengths s) (x : normOneUnits F K hquad) :
    (∃ u : unitaryCentralizer F K hquad lengths, determinantHom F K hquad lengths hp u = x) ↔
      ∃ c : S → normOneUnits F K hquad, weightedProduct lengths c = x := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(centralizerEquiv F K hquad lengths hp).symm u, ?_⟩
    rw [← determinantHom_coordinates F K hquad lengths hp, MulEquiv.apply_symm_apply, hu]
  · rintro ⟨c, hc⟩
    exact ⟨centralizerEquiv F K hquad lengths hp c,
      (determinantHom_coordinates F K hquad lengths hp c).trans hc⟩

/-- For lengths k*w_s with one w_s=1, the actual image is exactly kth powers. -/
theorem scaled_determinant_image (w : S → ℕ) (k : ℕ)
    (hp : ∀ s, 0 < k * w s) (s₀ : S) (hw : w s₀ = 1) (x : normOneUnits F K hquad) :
    (∃ u : unitaryCentralizer F K hquad (fun s => k * w s),
      determinantHom F K hquad (fun s => k * w s) hp u = x) ↔
        ∃ y : normOneUnits F K hquad, y ^ k = x := by
  rw [determinant_image_iff]
  exact exists_iff_power w k s₀ hw x

/-- A literal length-one block makes the determinant onto norm-one units. -/
theorem determinant_surjective_of_length_one (hp : ∀ s, 0 < lengths s)
    (s₀ : S) (h₀ : lengths s₀ = 1) :
    Function.Surjective (determinantHom F K hquad lengths hp) := by
  intro x
  rw [determinant_image_iff]
  exact exists_unweighted lengths s₀ h₀ x

end Feit.CenteredUnitaryDeterminantR3
