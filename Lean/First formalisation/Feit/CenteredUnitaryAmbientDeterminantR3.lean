import Feit.CenteredUnitaryDeterminantR3

/-! The determinant of every actual signed-H unitary matrix lies in the
actual norm-one field subgroup. This constructs the ambient homomorphism
needed for genuine determinant-kernel correction of a matrix transporter. -/

noncomputable section
namespace Feit.CenteredUnitaryAmbientDeterminantR3
open CenteredStringHermitianR2 CenteredUnitaryCayleyR2 CenteredUnitaryFiltrationR2
open CenteredUnitaryScalarCentralizerR3 CenteredUnitaryDeterminantR3
open CenteredCentralizerDeterminantR3 QuadraticFiniteFieldTraceOneR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

theorem det_sourceAdjoint (x : SourceMatrix K lengths) :
    (sourceAdjoint F K hquad lengths x).det = sigma F K hquad x.det := by
  rw [sourceAdjoint_formula, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  change (hermitianForm F K hquad lengths)⁻¹.det *
    ((sigma F K hquad).mapMatrix x).det * (hermitianForm F K hquad lengths).det = _
  rw [← (sigma F K hquad).map_det x, mul_right_comm]
  have h : (hermitianForm F K hquad lengths)⁻¹.det *
      (hermitianForm F K hquad lengths).det = 1 := by
    rw [← Matrix.det_mul, CenteredUnitaryCayleyR2.hermitianForm_inverse_mul, Matrix.det_one]
  rw [h, one_mul]

theorem unitDet_mem_normOneUnits (u : unitarySubgroup F K hquad lengths) :
    unitDet lengths u.val ∈ normOneUnits F K hquad := by
  rw [mem_normOneUnits]
  have h := congrArg Matrix.det
    ((mem_unitarySubgroup F K hquad lengths u.val).mp u.property).1
  rw [Matrix.det_mul, det_sourceAdjoint, Matrix.det_one] at h
  exact h

/-- The actual determinant on the full signed-H unitary matrix group. -/
def ambientDet : unitarySubgroup F K hquad lengths →* normOneUnits F K hquad :=
  ((unitDet lengths).comp (unitarySubgroup F K hquad lengths).subtype).codRestrict _
    (unitDet_mem_normOneUnits F K hquad lengths)

@[simp] theorem ambientDet_matrix_value (u : unitarySubgroup F K hquad lengths) :
    ((ambientDet F K hquad lengths u).val : K) = u.val.val.det := rfl

/-- The literal inclusion of the actual scalar centralizer in the unitary group. -/
def centralizerInclusion : unitaryCentralizer F K hquad lengths →*
    unitarySubgroup F K hquad lengths :=
  Subgroup.inclusion inf_le_left

theorem ambientDet_centralizer (hp : ∀ s, 0 < lengths s)
    (u : unitaryCentralizer F K hquad lengths) :
    ambientDet F K hquad lengths (centralizerInclusion F K hquad lengths u) =
      determinantHom F K hquad lengths hp u := rfl

theorem ambientDet_comp_centralizer (hp : ∀ s, 0 < lengths s) :
    (ambientDet F K hquad lengths).comp (centralizerInclusion F K hquad lengths) =
      determinantHom F K hquad lengths hp := rfl

/-- A length-one source block proves ambient surjectivity as well. -/
theorem ambientDet_surjective_of_length_one (hp : ∀ s, 0 < lengths s)
    (s₀ : S) (h₀ : lengths s₀ = 1) : Function.Surjective (ambientDet F K hquad lengths) := by
  intro x
  obtain ⟨u, hu⟩ := determinant_surjective_of_length_one F K hquad lengths hp s₀ h₀ x
  exact ⟨centralizerInclusion F K hquad lengths u, hu⟩

end Feit.CenteredUnitaryAmbientDeterminantR3
