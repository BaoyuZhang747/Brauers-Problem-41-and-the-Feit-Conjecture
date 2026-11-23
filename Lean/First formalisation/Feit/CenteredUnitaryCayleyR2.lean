import Feit.CenteredStringHermitianR2
import Feit.StarCayleyR2

/-! The all-characteristic Cayley correspondence for the actual signed
centered-string Hermitian matrix. The coefficient involution is the genuine
quadratic finite-field Frobenius and the matrix involution is the proved
adjoint for that exact form. The star structures below are local: this file
does not replace the usual matrix star globally. -/

noncomputable section
namespace Feit.CenteredUnitaryCayleyR2
open QuadraticFiniteFieldTraceOneR2 CenteredStringHermitianR2
open WeightedReversalHermitianR2 AllCharacteristicCayleyR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)

/-- The actual quadratic Frobenius as a coefficient star structure. -/
@[instance_reducible] def coefficientStarRing : StarRing K where
  star := sigma F K hquad
  star_involutive := sigma_involutive F K hquad
  star_mul a b := (map_mul (sigma F K hquad) a b).trans (mul_comm _ _)
  star_add := map_add (sigma F K hquad)

variable {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

abbrev SourceMatrix := Matrix (CenteredJordanSumR2.Index lengths)
  (CenteredJordanSumR2.Index lengths) K

/-- The actual signed-form adjoint, with all star laws derived. -/
@[instance_reducible] def matrixStarRing : StarRing (SourceMatrix K lengths) where
  star := sourceAdjoint F K hquad lengths
  star_involutive := sourceAdjoint_involutive F K hquad lengths
  star_mul := adjoint_mul _ _ _ (reversal_involutive lengths)
    (coefficients_ne_zero F K hquad lengths)
  star_add := adjoint_add _ _ _

/-- Literal unitary equations for the constructed signed Hermitian form. -/
def IsHUnitary (u : SourceMatrix K lengths) : Prop :=
  sourceAdjoint F K hquad lengths u * u = 1 ∧
    u * sourceAdjoint F K hquad lengths u = 1

/-- Literal skew-adjoint equation for the same form. -/
def IsHSkew (x : SourceMatrix K lengths) : Prop :=
  sourceAdjoint F K hquad lengths x = -x

theorem hermitianForm_inverse_mul :
    (hermitianForm F K hquad lengths)⁻¹ * hermitianForm F K hquad lengths = 1 := by
  rw [hermitianForm_inverse]
  exact inverse_mul_form _ _ (reversal_involutive lengths)
    (coefficients_ne_zero F K hquad lengths)

/-- The adjoint equation is exactly the usual Gram-matrix equation. -/
theorem adjoint_mul_self_iff_gram (u : SourceMatrix K lengths) :
    sourceAdjoint F K hquad lengths u * u = 1 ↔
      (u.map (sigma F K hquad)).transpose * hermitianForm F K hquad lengths * u =
        hermitianForm F K hquad lengths := by
  constructor
  · intro h
    calc
      _ = hermitianForm F K hquad lengths *
          (sourceAdjoint F K hquad lengths u * u) := by
        rw [sourceAdjoint_formula]
        simp only [← mul_assoc, hermitianForm_mul_inverse, one_mul]
      _ = _ := by rw [h, mul_one]
  · intro h
    calc
      _ = (hermitianForm F K hquad lengths)⁻¹ *
          ((u.map (sigma F K hquad)).transpose * hermitianForm F K hquad lengths * u) := by
        rw [sourceAdjoint_formula]
        simp only [mul_assoc]
      _ = _ := by rw [h, hermitianForm_inverse_mul]

/-- For invertible matrices the two-sided unitary predicate is precisely
preservation of the actual source Gram matrix. -/
theorem isHUnitary_iff_gram (u : SourceMatrix K lengths) (hu : IsUnit u) :
    IsHUnitary F K hquad lengths u ↔
      (u.map (sigma F K hquad)).transpose * hermitianForm F K hquad lengths * u =
        hermitianForm F K hquad lengths := by
  let := matrixStarRing F K hquad lengths
  change u ∈ unitary (SourceMatrix K lengths) ↔ _
  rw [hu.mem_unitary_iff_star_mul_self]
  exact adjoint_mul_self_iff_gram F K hquad lengths u

/-- The literal source forward formula, using the constructed trace-one scalar. -/
def sourceCayley (u : SourceMatrix K lengths) : SourceMatrix K lengths :=
  cayley (delta F K hquad) (sigma F K hquad (delta F K hquad)) u

/-- The literal source inverse formula. -/
def sourceUncayley (x : SourceMatrix K lengths) : SourceMatrix K lengths :=
  uncayley (delta F K hquad) (sigma F K hquad (delta F K hquad)) x

theorem sourceCayley_formula (u : SourceMatrix K lengths) :
    sourceCayley F K hquad lengths u = (u - 1) *
      Ring.inverse (delta F K hquad • u +
        sigma F K hquad (delta F K hquad) • (1 : SourceMatrix K lengths)) := rfl

theorem sourceUncayley_formula (x : SourceMatrix K lengths) :
    sourceUncayley F K hquad lengths x =
      (1 + sigma F K hquad (delta F K hquad) • x) *
        Ring.inverse (1 - delta F K hquad • x) := rfl

theorem sourceCayley_nilpotent (u : SourceMatrix K lengths) (hu : IsNilpotent (u - 1)) :
    IsNilpotent (sourceCayley F K hquad lengths u) :=
  cayley_nilpotent _ _ (delta_add_sigma F K hquad) u hu

theorem sourceUncayley_unipotent (x : SourceMatrix K lengths) (hx : IsNilpotent x) :
    IsNilpotent (sourceUncayley F K hquad lengths x - 1) :=
  uncayley_unipotent _ _ (delta_add_sigma F K hquad) x hx

theorem sourceCayley_skew (u : SourceMatrix K lengths) (hu : IsNilpotent (u - 1))
    (hunitary : IsHUnitary F K hquad lengths u) :
    IsHSkew F K hquad lengths (sourceCayley F K hquad lengths u) := by
  let := coefficientStarRing F K hquad
  let := matrixStarRing F K hquad lengths
  let : Star (SourceMatrix K lengths) := ⟨sourceAdjoint F K hquad lengths⟩
  let : StarModule K (SourceMatrix K lengths) :=
    ⟨adjoint_smul (sigma F K hquad) (reversal lengths)
      (coefficients F K hquad lengths) (reversal_involutive lengths)⟩
  exact StarCayleyR2.cayley_skew (delta F K hquad) (delta_add_sigma F K hquad) u hu hunitary

theorem sourceUncayley_unitary (x : SourceMatrix K lengths) (hx : IsNilpotent x)
    (hskew : IsHSkew F K hquad lengths x) :
    IsHUnitary F K hquad lengths (sourceUncayley F K hquad lengths x) := by
  let := coefficientStarRing F K hquad
  let := matrixStarRing F K hquad lengths
  let : Star (SourceMatrix K lengths) := ⟨sourceAdjoint F K hquad lengths⟩
  let : StarModule K (SourceMatrix K lengths) :=
    ⟨adjoint_smul (sigma F K hquad) (reversal lengths)
      (coefficients F K hquad lengths) (reversal_involutive lengths)⟩
  exact StarCayleyR2.uncayley_mem_unitary (delta F K hquad) x hx hskew

/-- The proved correspondence on the genuine signed-H rational point sets. -/
def skewNilpotentEquivUnitaryUnipotent :
    {x : SourceMatrix K lengths // IsNilpotent x ∧ IsHSkew F K hquad lengths x} ≃
      {u : SourceMatrix K lengths // IsNilpotent (u - 1) ∧ IsHUnitary F K hquad lengths u} := by
  letI := coefficientStarRing F K hquad
  letI := matrixStarRing F K hquad lengths
  letI : Star (SourceMatrix K lengths) := ⟨sourceAdjoint F K hquad lengths⟩
  letI : StarModule K (SourceMatrix K lengths) :=
    ⟨adjoint_smul (sigma F K hquad) (reversal lengths)
      (coefficients F K hquad lengths) (reversal_involutive lengths)⟩
  exact StarCayleyR2.skewNilpotentEquivUnitaryUnipotent
    (delta F K hquad) (delta_add_sigma F K hquad)

@[simp] theorem correspondence_apply
    (x : {x : SourceMatrix K lengths // IsNilpotent x ∧ IsHSkew F K hquad lengths x}) :
    (skewNilpotentEquivUnitaryUnipotent F K hquad lengths x).val =
      sourceUncayley F K hquad lengths x.val := rfl

@[simp] theorem correspondence_symm_apply
    (u : {u : SourceMatrix K lengths // IsNilpotent (u - 1) ∧ IsHUnitary F K hquad lengths u}) :
    ((skewNilpotentEquivUnitaryUnipotent F K hquad lengths).symm u).val =
      sourceCayley F K hquad lengths u.val := rfl

end Feit.CenteredUnitaryCayleyR2
