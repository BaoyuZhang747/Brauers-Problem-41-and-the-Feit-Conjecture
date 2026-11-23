import Feit.CoefficientNormalIntertwinersR2

/-! Replace the complex implementer on a whole associated system by one
over the original coefficient field, preserving every scalar of the SAME
return cochain. Normal character equality is deduced from the given matrix
identity; normal irreducibility and Schur extend the replacement to every
matrix. This is a descent step for the original BKNT common return. -/
noncomputable section
set_option Elab.async false
namespace Feit.BKNTOriginalIntertwinerDescentR51
open ProjectiveMatrixDuality

variable {K H I ι : Type*} [Field K] [Group H] [Finite H]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem exists_same_cochain_intertwiner_over
    (φ : K →+* ℂ) (R S : Representation K H (ι → K))
    [Representation.IsIrreducible (coordinateScalarExtension φ R)]
    [Representation.IsIrreducible (coordinateScalarExtension φ S)]
    (P Q : I → (Matrix ι ι K)ˣ) (normalIndex : H → I)
    (hP : ∀ h, P (normalIndex h) = representationMatrixOver R h)
    (hQ : ∀ h, Q (normalIndex h) = representationMatrixOver S h)
    (c : I → Kˣ) (hc : ∀ h, c (normalIndex h) = 1)
    (T : (Matrix ι ι ℂ)ˣ)
    (hT : ∀ i, mapUnits φ (P i) =
      scalar (Units.map φ.toMonoidHom (c i)) * MulAut.conj T (mapUnits φ (Q i))) :
    ∃ V : (Matrix ι ι K)ˣ,
      ∀ i, P i = scalar (c i) * MulAut.conj V (Q i) := by
  have hnormal (h : H) :
      representationMatrix (coordinateScalarExtension φ R) h =
        MulAut.conj T (representationMatrix (coordinateScalarExtension φ S) h) := by
    simpa only [hP, hQ, hc, map_one, one_mul, mapUnits_representation]
      using hT (normalIndex h)
  have hchar : (coordinateScalarExtension φ R).character =
      (coordinateScalarExtension φ S).character := by
    funext h
    change LinearMap.trace ℂ (ι → ℂ) ((coordinateScalarExtension φ R) h) =
      LinearMap.trace ℂ (ι → ℂ) ((coordinateScalarExtension φ S) h)
    have ht := congrArg (fun A : (Matrix ι ι ℂ)ˣ => Matrix.trace (A : Matrix ι ι ℂ))
      (hnormal h)
    have hmatrix (L : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) :
        LinearMap.toMatrixAlgEquiv' L = LinearMap.toMatrix' L := rfl
    simpa only [MulAut.conj_apply, Units.val_mul, representationMatrix_coe, hmatrix,
      Matrix.trace_units_conj, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι),
      LinearMap.toMatrix_eq_toMatrix']
      using ht
  obtain ⟨V, hV⟩ := exists_normal_matrix_of_complex_character_eq φ R S hchar
  have hcompare (h : H) :
      MulAut.conj T (representationMatrix (coordinateScalarExtension φ S) h) =
      MulAut.conj (mapUnits φ V) (representationMatrix (coordinateScalarExtension φ S) h) := by
    rw [← hnormal]
    simpa only [mapUnits_conj, mapUnits_representation] using congrArg (mapUnits φ) (hV h)
  refine ⟨V, fun i => ?_⟩
  apply mapUnits_injective φ
  rw [map_mul, mapUnits_scalar, mapUnits_conj, hT]
  rw [conjugations_eq_of_irreducible (coordinateScalarExtension φ S)
    T (mapUnits φ V) hcompare]

#check exists_same_cochain_intertwiner_over
end Feit.BKNTOriginalIntertwinerDescentR51
