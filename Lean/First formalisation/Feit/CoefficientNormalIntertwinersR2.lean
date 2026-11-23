import Feit.CoefficientMatrixSchurR2
import Feit.CyclotomicCharacterMatrixReturn
import Feit.ComplexCharacterConjugation
import Feit.CharacterTransport

/-! Dual and coefficient intertwiners over the original coefficient field. -/

noncomputable section
namespace Feit.ProjectiveMatrixDuality

variable {K H ι : Type*} [Field K] [Group H]
  [Fintype ι] [DecidableEq ι]

theorem coordinateScalarExtension_domain_comp
    {J : Type*} [Group J] (φ : K →+* ℂ)
    (ρ : Representation K H (ι → K)) (f : J →* H) :
    coordinateScalarExtension φ (ρ.comp f) = (coordinateScalarExtension φ ρ).comp f := by
  ext j
  rfl

theorem representationMatrixOver_coefficient (σ : K ≃+* K)
    (ρ : Representation K H (ι → K)) (h : H) :
    representationMatrixOver (coordinateScalarExtension σ.toRingHom ρ) h =
      coefficient σ (representationMatrixOver ρ h) := by
  apply Units.ext
  exact toMatrix_coordinateScalarExtension σ.toRingHom ρ h

def dualRepresentationOver (ρ : Representation K H (ι → K)) :
    Representation K H (ι → K) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp
    ((Units.coeHom (Matrix ι ι K)).comp (dual.comp (representationMatrixOver ρ)))

theorem representationMatrixOver_dual (ρ : Representation K H (ι → K)) (h : H) :
    representationMatrixOver (dualRepresentationOver ρ) h =
      dual (representationMatrixOver ρ h) := by
  apply Units.ext
  exact LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _

theorem dualRepresentationOver_character (ρ : Representation K H (ι → K)) (h : H) :
    (dualRepresentationOver ρ).character h = ρ.character h⁻¹ := by
  change LinearMap.trace K (ι → K)
    (Matrix.toLin' (dual (representationMatrixOver ρ h) : Matrix ι ι K)) = _
  rw [Matrix.trace_toLin'_eq, dual_coe, ← map_inv (representationMatrixOver ρ),
    representationMatrixOver_coe, Matrix.trace_transpose]
  exact (LinearMap.trace_eq_matrix_trace K (Pi.basisFun K ι) (ρ h⁻¹)).symm

variable [Finite H]

/-- Character equality after the actual complex embedding produces a
matrix intertwiner over K itself. -/
theorem exists_normal_matrix_of_complex_character_eq
    (φ : K →+* ℂ) (R S : Representation K H (ι → K))
    [Representation.IsIrreducible (coordinateScalarExtension φ R)]
    (hchar : (coordinateScalarExtension φ R).character =
      (coordinateScalarExtension φ S).character) :
    ∃ T : (Matrix ι ι K)ˣ, ∀ h,
      representationMatrixOver R h = MulAut.conj T (representationMatrixOver S h) := by
  obtain ⟨e⟩ := Feit.coefficientEquiv_of_complex_character_eq φ R S hchar
  let L := LinearMap.GeneralLinearGroup.ofLinearEquiv e.symm.toLinearEquiv
  let T : (Matrix ι ι K)ˣ := Units.map LinearMap.toMatrixAlgEquiv'.toMonoidHom L
  refine ⟨T, ?_⟩
  intro h
  have hm : (T : Matrix ι ι K) * (representationMatrixOver S h : Matrix ι ι K) =
      (representationMatrixOver R h : Matrix ι ι K) * (T : Matrix ι ι K) := by
    have hh := congrArg LinearMap.toMatrixAlgEquiv' (e.symm.isIntertwining' h)
    change LinearMap.toMatrixAlgEquiv' (e.symm.toLinearEquiv.toLinearMap * S h) =
      LinearMap.toMatrixAlgEquiv' (R h * e.symm.toLinearEquiv.toLinearMap) at hh
    rw [map_mul, map_mul] at hh
    exact hh
  apply Units.ext
  change (representationMatrixOver R h : Matrix ι ι K) =
    (T : Matrix ι ι K) * (representationMatrixOver S h : Matrix ι ι K) *
      (↑T⁻¹ : Matrix ι ι K)
  rw [hm, Matrix.mul_assoc, Units.mul_inv, mul_one]

theorem exists_normal_duality_matrix_over
    (φ : K →+* ℂ) (ρ : Representation K H (ι → K))
    [Representation.IsIrreducible (coordinateScalarExtension φ ρ)]
    (a : MulAut H)
    (hchar : ∀ h, (coordinateScalarExtension φ ρ).character (a h) =
      star ((coordinateScalarExtension φ ρ).character h)) :
    ∃ T : (Matrix ι ι K)ˣ, ∀ h,
      representationMatrixOver ρ (a h) = MulAut.conj T (dual (representationMatrixOver ρ h)) := by
  let ρa : Representation K H (ι → K) := ρ.comp a.toMonoidHom
  let : Representation.IsIrreducible (coordinateScalarExtension φ ρa) := by
    rw [show ρa = ρ.comp a.toMonoidHom from rfl, coordinateScalarExtension_domain_comp]
    exact (Feit.isIrreducible_comp_iff_of_surjective _ a.toMonoidHom a.surjective).mpr
      inferInstance
  have hchars : (coordinateScalarExtension φ ρa).character =
      (coordinateScalarExtension φ (dualRepresentationOver ρ)).character := by
    funext h
    rw [show ρa = ρ.comp a.toMonoidHom from rfl, coordinateScalarExtension_domain_comp]
    change (coordinateScalarExtension φ ρ).character (a h) = _
    rw [hchar, coordinateScalarExtension_character φ (dualRepresentationOver ρ), dualRepresentationOver_character,
      ← coordinateScalarExtension_character, ComplexCharacterConjugation.character_inv]
  obtain ⟨T, hT⟩ := exists_normal_matrix_of_complex_character_eq φ ρa
    (dualRepresentationOver ρ) hchars
  refine ⟨T, fun h => ?_⟩
  simpa only [ρa, representationMatrixOver_comp, representationMatrixOver_dual,
    MulEquiv.coe_toMonoidHom] using hT h

/-- Every automorphism fixing the actual normal traces has an intertwiner
over K. No automorphism of C extending it is used or assumed. -/
theorem exists_normal_coefficient_matrix
    (φ : K →+* ℂ) (ρ : Representation K H (ι → K))
    [Representation.IsIrreducible (coordinateScalarExtension φ ρ)]
    (σ : K ≃+* K) (hfix : ∀ h, σ (ρ.character h) = ρ.character h) :
    ∃ S : (Matrix ι ι K)ˣ, ∀ h,
      coefficient σ (representationMatrixOver ρ h) = MulAut.conj S (representationMatrixOver ρ h) := by
  let Rσ := coordinateScalarExtension σ.toRingHom ρ
  let : Representation.IsIrreducible (coordinateScalarExtension φ Rσ) :=
    coordinateScalarExtension_irreducible_twice φ σ.toRingHom ρ
  have hchars : (coordinateScalarExtension φ Rσ).character =
      (coordinateScalarExtension φ ρ).character := by
    funext h
    simp only [Rσ, coordinateScalarExtension_character]
    exact congrArg φ (hfix h)
  obtain ⟨S, hS⟩ := exists_normal_matrix_of_complex_character_eq φ Rσ ρ hchars
  refine ⟨S, fun h => ?_⟩
  simpa only [Rσ, representationMatrixOver_coefficient] using hS h

end Feit.ProjectiveMatrixDuality
