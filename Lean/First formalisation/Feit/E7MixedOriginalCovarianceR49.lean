import Feit.CoefficientNormalIntertwinersR2
import Feit.CyclicIrreducibleExtension
import Feit.CyclicRepresentationGeneratorR18

/-! The mixed-factor manuscript's prescribed-generator argument over the SAME
coefficient field. The actual character relation constructs an intertwiner J;
the absolutely irreducible normal restriction compares J with the generator T
of the already chosen normal/field extension. Thus T has the required twisted
covariance on the whole regular group, with its own period retained. This is
an original representation connection, not a cited covariance outcome. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7MixedOriginalCovarianceR49
open Representation ProjectiveMatrixDuality CyclicAutomorphismAmbient
  CyclicAutomorphismRepresentationR14

variable {H K : Type} [Group H] [Finite H] [Field K]
  {r : ℕ} [Nonempty (Fin r)]
  (coeff : K →+* ℂ) (N : Subgroup H) [N.Normal]
  (R : Representation K H (Fin r → K))
  [IsIrreducible (coordinateScalarExtension coeff (R.comp N.subtype))]
  (phi : MulAut H) (phiN : MulAut N)
  (hphi : ∀ n : N, phi (n : H)=(phiN n : H))
  (U : Representation K (Ambient phiN) (Fin r → K))
  (hU : ∀ n : N, U (SemidirectProduct.inl n)=R (n : H))
  (lambda : H →* Kˣ) (hlambda : ∀ n : N, lambda (n : H)=1)
  (hchar : ∀ g : H, (coordinateScalarExtension coeff R).character g =
    coeff (lambda g : K) * (coordinateScalarExtension coeff R).character (phi g))

include hphi hU hlambda hchar in
/-- The matrix is the literal chosen U-generator, not a newly selected J. -/
theorem original_prescribed_twisted_covariance :
    ∀ g : H,
      representationMatrixOver U (generatorElement phiN) * representationMatrixOver R g =
        scalar (lambda g) * representationMatrixOver R (phi g) *
          representationMatrixOver U (generatorElement phiN) := by
  letI : IsIrreducible ((coordinateScalarExtension coeff R).comp N.subtype) := by
    rw [← coordinateScalarExtension_domain_comp]
    infer_instance
  letI : IsIrreducible (coordinateScalarExtension coeff R) :=
    CyclicIrreducibleExtension.irreducible_of_restriction N _
  let S := WreathTensor.scalarTwist lambda (R.comp phi.toMonoidHom)
  have hS (g : H) : representationMatrixOver S g =
      scalar (lambda g) * representationMatrixOver R (phi g) := by
    apply Units.ext
    rw [Units.val_mul,representationMatrixOver_coe,representationMatrixOver_coe,scalar_coe]
    change LinearMap.toMatrixAlgEquiv' ((lambda g : K) • R (phi g)) =
      ((lambda g : K) • (1 : Matrix (Fin r) (Fin r) K)) *
        LinearMap.toMatrixAlgEquiv' (R (phi g))
    simp only [map_smul, smul_mul_assoc, one_mul]
  have hchars : (coordinateScalarExtension coeff R).character =
      (coordinateScalarExtension coeff S).character := by
    funext g
    rw [hchar, coordinateScalarExtension_character coeff S]
    change coeff (lambda g : K) * (coordinateScalarExtension coeff R).character (phi g) =
      coeff (LinearMap.trace K _ ((lambda g : K) • R (phi g)))
    rw [map_smul, smul_eq_mul, map_mul, coordinateScalarExtension_character]
    rfl
  obtain ⟨A,hA⟩ := exists_normal_matrix_of_complex_character_eq coeff R S hchars
  let J := A⁻¹
  let T := representationMatrixOver U (generatorElement phiN)
  have hJ (g : H) : MulAut.conj J (representationMatrixOver R g) =
      scalar (lambda g) * representationMatrixOver R (phi g) := by
    rw [hA g]
    change A⁻¹ * (A * representationMatrixOver S g * A⁻¹) * A = _
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using hS g
  have hT (n : N) : MulAut.conj T (representationMatrixOver R (n : H)) =
      representationMatrixOver R (phi (n : H)) := by
    apply Units.ext
    have hh := congrArg LinearMap.toMatrixAlgEquiv'
      (CyclicRepresentationGeneratorR18.covariance phiN (R.comp N.subtype) U hU n)
    rw [map_mul, map_mul] at hh
    change (T : Matrix (Fin r) (Fin r) K) *
        (representationMatrixOver R (n : H) : Matrix (Fin r) (Fin r) K) *
        (T⁻¹ : (Matrix (Fin r) (Fin r) K)ˣ).val =
      (representationMatrixOver R (phi (n : H)) : Matrix (Fin r) (Fin r) K)
    rw [hphi]
    exact hh
  have hcompare (n : N) :
      MulAut.conj J (representationMatrixOver (R.comp N.subtype) n) =
      MulAut.conj T (representationMatrixOver (R.comp N.subtype) n) := by
    rw [representationMatrixOver_comp, hJ]
    change scalar (lambda (n : H)) * representationMatrixOver R (phi (n : H)) =
      MulAut.conj T (representationMatrixOver R (n : H))
    rw [hlambda n, map_one, one_mul, hT]
  intro g
  have he := conjugations_eq_over_of_irreducible coeff (R.comp N.subtype) J T hcompare
    (representationMatrixOver R g)
  have ht : T * representationMatrixOver R g * T⁻¹ =
      scalar (lambda g) * representationMatrixOver R (phi g) := he.symm.trans (hJ g)
  have hm := congrArg (fun z => z*T) ht
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using hm

/-- Its exact period is inherited from the SAME normal/field extension. -/
theorem original_prescribed_period :
    representationMatrixOver U (generatorElement phiN) ^ orderOf phiN=1 := by
  rw [← map_pow, CyclicRepresentationGeneratorR18.generator_power, map_one]

#check original_prescribed_twisted_covariance
#check original_prescribed_period

end Feit.E7MixedOriginalCovarianceR49
