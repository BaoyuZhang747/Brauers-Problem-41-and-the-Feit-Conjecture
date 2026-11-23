import Feit.ProjectiveDualityReturnR2
import Feit.CharacterTransport
import Feit.CharacterHom
import Feit.ComplexCharacterConjugation

/-!
# The normal duality matrix from the actual character equation

The inverse-transpose coordinate representation has the contragredient
character. Character equality therefore supplies an invertible normal
intertwiner; no matrix or cochain compatibility is postulated.
-/

noncomputable section
namespace Feit.ProjectiveMatrixDuality

variable {N ι : Type*} [Group N] [Fintype ι] [DecidableEq ι]

def dualRepresentation (ρ : Representation ℂ N (ι → ℂ)) :
    Representation ℂ N (ι → ℂ) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp
    ((Units.coeHom (Matrix ι ι ℂ)).comp (dual.comp (representationMatrix ρ)))

theorem dualRepresentation_character (ρ : Representation ℂ N (ι → ℂ)) (n : N) :
    (dualRepresentation ρ).character n = ρ.character n⁻¹ := by
  change LinearMap.trace ℂ (ι → ℂ)
    (Matrix.toLin' (dual (representationMatrix ρ n) : Matrix ι ι ℂ)) = _
  rw [Matrix.trace_toLin'_eq, dual_coe, ← map_inv (representationMatrix ρ),
    representationMatrix_coe, Matrix.trace_transpose]
  exact (LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι) (ρ n⁻¹)).symm

/-- Actual dual-character equality supplies the inverse-transpose intertwiner. -/
theorem exists_normal_duality_matrix [Finite N]
    (ρ : Representation ℂ N (ι → ℂ)) [Representation.IsIrreducible ρ]
    (a : MulAut N) (hchar : ∀ n, ρ.character (a n) = star (ρ.character n)) :
    ∃ T : (Matrix ι ι ℂ)ˣ, ∀ n,
      representationMatrix ρ (a n) = MulAut.conj T (dual (representationMatrix ρ n)) := by
  let ρa : Representation ℂ N (ι → ℂ) := ρ.comp a.toMonoidHom
  let : Representation.IsIrreducible ρa :=
    (Feit.isIrreducible_comp_iff_of_surjective ρ a.toMonoidHom a.surjective).mpr
      inferInstance
  have hchars : ρa.character = (dualRepresentation ρ).character := by
    funext n
    change ρ.character (a n) = _
    rw [hchar, dualRepresentation_character, ComplexCharacterConjugation.character_inv]
  obtain ⟨e⟩ := Feit.nonempty_representationEquiv_of_character_eq_of_irreducible_left
    ρa (dualRepresentation ρ) hchars
  let L := LinearMap.GeneralLinearGroup.ofLinearEquiv e.symm.toLinearEquiv
  let T : (Matrix ι ι ℂ)ˣ := Units.map LinearMap.toMatrixAlgEquiv'.toMonoidHom L
  refine ⟨T, ?_⟩
  intro n
  have hm : (T : Matrix ι ι ℂ) * (dual (representationMatrix ρ n) : Matrix ι ι ℂ) =
      (representationMatrix ρ (a n) : Matrix ι ι ℂ) * (T : Matrix ι ι ℂ) := by
    have h := congrArg LinearMap.toMatrixAlgEquiv' (e.symm.isIntertwining' n)
    change LinearMap.toMatrixAlgEquiv'
      (e.symm.toLinearEquiv.toLinearMap * (dualRepresentation ρ) n) =
      LinearMap.toMatrixAlgEquiv' (ρa n * e.symm.toLinearEquiv.toLinearMap) at h
    rw [map_mul, map_mul] at h
    change LinearMap.toMatrixAlgEquiv' e.symm.toLinearEquiv.toLinearMap *
      LinearMap.toMatrixAlgEquiv' (Matrix.toLinAlgEquiv'
        (dual (representationMatrix ρ n) : Matrix ι ι ℂ)) = _ at h
    rw [LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv'] at h
    exact h
  apply Units.ext
  change (representationMatrix ρ (a n) : Matrix ι ι ℂ) =
    (T : Matrix ι ι ℂ) * (dual (representationMatrix ρ n) : Matrix ι ι ℂ) *
      (↑T⁻¹ : Matrix ι ι ℂ)
  rw [hm, Matrix.mul_assoc, Units.mul_inv, mul_one]

end Feit.ProjectiveMatrixDuality
