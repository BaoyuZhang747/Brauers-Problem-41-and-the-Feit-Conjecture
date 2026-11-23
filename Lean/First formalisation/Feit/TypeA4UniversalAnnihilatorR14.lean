import Feit.TypeA4PrimeAnnihilatorR14

/-! The universal Laurent annihilator and every nonzero rational
specialization, from the original basis and absolute-simplicity inputs.
The intermediate prime-identity hypothesis is discharged by the actual
prime-parameter theorem; no new background premise is introduced. -/

noncomputable section
namespace Feit.TypeA4UniversalAnnihilatorR14
open CoxeterHeckePresentationR2 HeckeCoxeterBasisInputR2 HeckeAbsoluteSimpleInputR2
open TypeA4AnnihilatorR13 HeckeCoefficientChangeR13

theorem universal_eq_zero (hBasis : TypeABasisInput.{0})
    (hAbsolute : TypeAAbsoluteSimpleInput.{0,0}) :
    annihilator (LaurentPolynomial.T 1 : LaurentPolynomial ℚ) = 0 :=
  universal_eq_zero_of_prime hBasis
    (TypeA4PrimeAnnihilatorR14.prime_eq_zero hBasis hAbsolute)

theorem rational_eq_zero (hBasis : TypeABasisInput.{0})
    (hAbsolute : TypeAAbsoluteSimpleInput.{0,0}) (q : ℚ) (hq : q ≠ 0) :
    annihilator q = 0 := by
  let φ := LaurentPolynomial.eval₂ (RingHom.id ℚ) (Units.mk0 q hq)
  have hv : φ (LaurentPolynomial.T 1) = q := by
    simp only [φ, LaurentPolynomial.eval₂_T, zpow_one, Units.val_mk0]
  have he := congrArg
    (changeCoefficients φ (CoxeterMatrix.A 4) (fun _ => LaurentPolynomial.T 1))
    (universal_eq_zero hBasis hAbsolute)
  have he' : annihilator (φ (LaurentPolynomial.T 1)) = 0 :=
    (change_annihilator φ (LaurentPolynomial.T 1)).symm.trans
      (he.trans (map_zero _))
  exact (congrArg (fun r : ℚ => annihilator r = 0) hv).mp he'

end Feit.TypeA4UniversalAnnihilatorR14
