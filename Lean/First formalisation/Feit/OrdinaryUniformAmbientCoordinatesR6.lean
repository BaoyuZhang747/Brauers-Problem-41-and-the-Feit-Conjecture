import Feit.OrdinaryUniformBetaCoordinatesR6
import Feit.SourceSingleStringFullGreenR6

/-! Exact LiesAbove transport between the canonical uniform SL/SU
coordinates and the original centered coordinates of the scalar-value
theorem. Both ambient matrix squares are proved, including the unitary
dimension cast after the fixed Hermitian isometry. No restriction-character
comparison or desired constituent premise is supplied. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.OrdinaryUniformAmbientCoordinatesR6
open OrdinaryUniformSelectorCoordinatesR6 OrdinaryUniformBetaCoordinatesR6
open OrdinaryUniformTorusLabelR6 CenteredUnipotentCharacterValuesR2
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

section Transport
variable {A B G H : Type} [Group A] [Group B] [Group G] [Group H]
  [Finite A] [Finite B]

private theorem liesAbove_of_square (e : A ≃* B) (E : G ≃* H)
    (i : A →* G) (j : B →* H) (hsquare : ∀ x, E (i x) = j (e x))
    (χ : Irr B) (ρ : Irr H) :
    Irr.LiesAbove i (VirtualFiberProduct.pullbackIrr e χ) (VirtualFiberProduct.pullbackIrr E ρ) ↔
      Irr.LiesAbove j χ ρ := by
  have hχ : (VirtualFiberProduct.pullbackIrr e χ : A → ℂ) = fun x => χ (e x) :=
    funext (VirtualFiberProduct.pullbackIrr_apply e χ)
  have hρ : (VirtualFiberProduct.pullbackIrr E ρ : G → ℂ) ∘ i =
      fun x => ρ (j (e x)) := by
    funext x
    simp only [Function.comp_apply, VirtualFiberProduct.pullbackIrr_apply, hsquare]
  unfold Irr.LiesAbove
  rw [hχ, hρ]
  have hp := VirtualFiberProduct.pairing_comp_equiv e (χ : B → ℂ) ((ρ : H → ℂ) ∘ j)
  constructor
  · intro hn hz
    exact hn (hp.trans hz)
  · intro hn hz
    exact hn (hp.symm.trans hz)
end Transport

section Linear
variable (K : Type) [Field K] [Finite K] (k a : ℕ)

omit [Finite K] in
theorem linear_ambient_square
    (g : SourceLinearStaircaseIsotypicR3.Ambient K (uniformLengths k a)) :
    StandardLinearInductionR3.ambientEquiv K (uniformLengths k a) (rank k a)
        (sum_lengths_rank k a) (Matrix.SpecialLinearGroup.toGL g) =
      Matrix.SpecialLinearGroup.toGL (linearEquiv K k a g) :=
  (StandardLinearCharacterCoordinatesR3.toGL_specialEquiv K (uniformLengths k a)
    (rank k a) (sum_lengths_rank k a) g).symm

theorem linear_liesAbove_iff
    (χ : Irr (Matrix.SpecialLinearGroup (Fin (rank k a)) K))
    (ρ : Irr (StandardLinearInductionR3.generalLinear K (rank k a))) :
    Irr.LiesAbove Matrix.SpecialLinearGroup.toGL
      (VirtualFiberProduct.pullbackIrr (linearEquiv K k a) χ)
      (VirtualFiberProduct.pullbackIrr
        (StandardLinearInductionR3.ambientEquiv K (uniformLengths k a) (rank k a)
          (sum_lengths_rank k a)) ρ) ↔
      Irr.LiesAbove Matrix.SpecialLinearGroup.toGL χ ρ :=
  liesAbove_of_square (linearEquiv K k a)
    (StandardLinearInductionR3.ambientEquiv K (uniformLengths k a) (rank k a)
      (sum_lengths_rank k a)) _ _ (linear_ambient_square K k a) χ ρ
end Linear

section Unitary
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)

private theorem reindex_toGU_cast {n m : ℕ} (heq : n = m)
    (g : standardSU F K hquad n) :
    HermitianIsometryGroupEquivR3.standardReindexEquiv (finCongr heq)
      (QuadraticFiniteFieldTraceOneR2.sigma F K hquad).toRingEquiv (toGU F K hquad n g) =
      toGU F K hquad m ((show standardSU F K hquad n ≃* standardSU F K hquad m by rw [heq]) g) := by
  subst m
  apply Subtype.ext
  apply Units.ext
  ext i j
  rfl

variable (k a : ℕ)

theorem unitary_ambient_square
    (g : SourceUnitaryStaircaseIsotypicR3.Ambient F K hquad (uniformLengths k a)) :
    SourceSingleStringFullGreenR6.unitaryAmbientEquiv F K hquad (uniformLengths k a)
        (rank k a) (sum_lengths_rank k a)
        (CenteredUnitaryUnipotentGenerationR3.specialUnitaryInclusion F K hquad (uniformLengths k a) g) =
      toGU F K hquad (rank k a) (unitaryAmbientEquiv F K hquad k a g) := by
  change HermitianIsometryGroupEquivR3.standardReindexEquiv (finCongr (sum_lengths_rank k a))
    (QuadraticFiniteFieldTraceOneR2.sigma F K hquad).toRingEquiv
      (standardUnitaryEquiv F K hquad (uniformLengths k a)
        (sourceToGU F K hquad (uniformLengths k a) g)) = _
  rw [← standardSpecialUnitaryEquiv_toGU]
  exact reindex_toGU_cast F K hquad (sum_lengths_rank k a)
    (standardSpecialUnitaryEquiv F K hquad (uniformLengths k a) g)

local instance : Finite (SourceUnitaryStaircaseIsotypicR3.Ambient F K hquad (uniformLengths k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (rank k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

theorem unitary_liesAbove_iff (χ : Irr (standardSU F K hquad (rank k a)))
    (ρ : Irr (standardGU F K hquad (rank k a))) :
    Irr.LiesAbove
      (CenteredUnitaryUnipotentGenerationR3.specialUnitaryInclusion F K hquad (uniformLengths k a))
      (VirtualFiberProduct.pullbackIrr (unitaryAmbientEquiv F K hquad k a) χ)
      (VirtualFiberProduct.pullbackIrr
        (SourceSingleStringFullGreenR6.unitaryAmbientEquiv F K hquad (uniformLengths k a)
          (rank k a) (sum_lengths_rank k a)) ρ) ↔
      Irr.LiesAbove (toGU F K hquad (rank k a)) χ ρ :=
  liesAbove_of_square (unitaryAmbientEquiv F K hquad k a)
    (SourceSingleStringFullGreenR6.unitaryAmbientEquiv F K hquad (uniformLengths k a)
      (rank k a) (sum_lengths_rank k a)) _ _ (unitary_ambient_square F K hquad k a) χ ρ
end Unitary
end Feit.OrdinaryUniformAmbientCoordinatesR6
