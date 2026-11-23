import Feit.ConductorWidthFieldsLocal

/-! # The local groups are the actual cyclotomic restriction images

This identifies the concrete fixed-intersection definition with the image of
`Gal(ℚ_c / ℚ_(c/p))` in `Gal(F/ℚ)`, as stated in the manuscript. The maps are
actual algebra automorphism restrictions, with the inclusion into `ℂ` fixed.
-/

noncomputable section
namespace Feit.ConductorWidth

def cyclotomicRestriction {F : IntermediateField ℚ ℂ}
    (hF : HasCyclotomicConductor F) :
    (cyclotomicField (conductor F) ≃ₐ[ℚ] cyclotomicField (conductor F)) →*
      (F ≃ₐ[ℚ] F) := by
  letI := field_isAbelianGalois hF
  let hFC := le_cyclotomicField_conductor hF
  letI : Algebra F (cyclotomicField (conductor F)) :=
    (IntermediateField.inclusion hFC).toAlgebra
  letI : IsScalarTower ℚ F (cyclotomicField (conductor F)) :=
    IsScalarTower.of_algHom (IntermediateField.inclusion hFC)
  exact AlgEquiv.restrictNormalHom F

theorem cyclotomicRestriction_commutes {F : IntermediateField ℚ ℂ}
    (hF : HasCyclotomicConductor F)
    (σ : cyclotomicField (conductor F) ≃ₐ[ℚ] cyclotomicField (conductor F)) (x : F) :
    IntermediateField.inclusion (le_cyclotomicField_conductor hF)
        (cyclotomicRestriction hF σ x) =
      σ (IntermediateField.inclusion (le_cyclotomicField_conductor hF) x) := by
  letI := field_isAbelianGalois hF
  let hFC := le_cyclotomicField_conductor hF
  letI : Algebra F (cyclotomicField (conductor F)) :=
    (IntermediateField.inclusion hFC).toAlgebra
  letI : IsScalarTower ℚ F (cyclotomicField (conductor F)) :=
    IsScalarTower.of_algHom (IntermediateField.inclusion hFC)
  exact AlgEquiv.restrictNormal_commutes σ F x

theorem cyclotomicRestriction_surjective {F : IntermediateField ℚ ℂ}
    (hF : HasCyclotomicConductor F) : Function.Surjective (cyclotomicRestriction hF) := by
  letI : NeZero (conductor F) := ⟨(conductor_pos hF).ne'⟩
  letI := field_isAbelianGalois hF
  let hFC := le_cyclotomicField_conductor hF
  letI : Algebra F (cyclotomicField (conductor F)) :=
    (IntermediateField.inclusion hFC).toAlgebra
  letI : IsScalarTower ℚ F (cyclotomicField (conductor F)) :=
    IsScalarTower.of_algHom (IntermediateField.inclusion hFC)
  exact AlgEquiv.restrictNormalHom_surjective (cyclotomicField (conductor F))

def ambientPrimeKernel (F : IntermediateField ℚ ℂ) (p : ℕ)
    (hpc : p ∣ conductor F) :
    Subgroup (cyclotomicField (conductor F) ≃ₐ[ℚ] cyclotomicField (conductor F)) :=
  (IntermediateField.restrict
    (cyclotomicField_le_of_dvd (Nat.div_dvd_of_dvd hpc))).fixingSubgroup

set_option backward.isDefEq.respectTransparency false in
theorem mem_fixedField_ambientPrimeKernel_image
    {F : IntermediateField ℚ ℂ} (hF : HasCyclotomicConductor F)
    (p : ℕ) (hpc : p ∣ conductor F) (x : F) :
    x ∈ IntermediateField.fixedField
        ((ambientPrimeKernel F p hpc).map (cyclotomicRestriction hF)) ↔
      (x : ℂ) ∈ cyclotomicField (conductor F / p) := by
  letI : NeZero (conductor F) := ⟨(conductor_pos hF).ne'⟩
  letI : IsGalois ℚ (cyclotomicField (conductor F)) := cyclotomicField_isGalois _
  let hFC := le_cyclotomicField_conductor hF
  let j := IntermediateField.inclusion hFC
  let hLC := cyclotomicField_le_of_dvd (Nat.div_dvd_of_dvd hpc)
  constructor
  · intro hx
    have hfixed : j x ∈ IntermediateField.fixedField (ambientPrimeKernel F p hpc) := by
      apply (IntermediateField.mem_fixedField_iff _ (j x)).2
      intro σ hσ
      have hr := (IntermediateField.mem_fixedField_iff _ x).1 hx
        (cyclotomicRestriction hF σ) (Subgroup.mem_map.mpr ⟨σ, hσ, rfl⟩)
      exact (cyclotomicRestriction_commutes hF σ x).symm.trans (congrArg j hr)
    change j x ∈ IntermediateField.fixedField
      (IntermediateField.restrict hLC).fixingSubgroup at hfixed
    rw [IsGalois.fixedField_fixingSubgroup] at hfixed
    exact (IntermediateField.mem_restrict hLC (j x)).1 hfixed
  · intro hx
    apply (IntermediateField.mem_fixedField_iff _ x).2
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.mp hτ
    apply j.injective
    exact (cyclotomicRestriction_commutes hF σ x).trans
      ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ (j x)
        ((IntermediateField.mem_restrict hLC (j x)).2 hx))

/-- Identification of the manuscript's `I_p` with the constructed group. -/
theorem localGroup_eq_cyclotomic_image
    {F : IntermediateField ℚ ℂ} (hF : HasCyclotomicConductor F)
    (p : ℕ) (hpc : p ∣ conductor F) :
    localGroup F p = (ambientPrimeKernel F p hpc).map (cyclotomicRestriction hF) := by
  letI := field_finiteDimensional hF
  letI := field_isAbelianGalois hF
  have h : IntermediateField.fixedField (localGroup F p) =
      IntermediateField.fixedField
        ((ambientPrimeKernel F p hpc).map (cyclotomicRestriction hF)) := by
    ext x
    rw [mem_localGroup_fixedField hF, mem_fixedField_ambientPrimeKernel_image hF]
  have hf := congrArg (fun E : IntermediateField ℚ F => E.fixingSubgroup) h
  simpa only [IntermediateField.fixingSubgroup_fixedField] using hf

end Feit.ConductorWidth
