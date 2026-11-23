import Feit.RationalLatticeFractionalRealizationR8
import Feit.SourceFiniteFieldConventionR5

/-! Literal exponential evaluation of Q/Z and its signed fraction formula.
Only fractions with a denominator prime to p are pulled back along the
SAME supplied source convention. No map from all Q/Z into characteristic-p
units, and no new roots-of-unity convention, is introduced. -/
noncomputable section
namespace Feit.RationalFractionalRootsR8
open RationalLatticeFractionalRealizationR8

def rationalExp : ℚ →+ Additive ℂˣ where
  toFun q := Additive.ofMul (Units.mk0
    (Complex.exp ((q : ℂ)*(2*Real.pi*Complex.I))) (Complex.exp_ne_zero _))
  map_zero' := by
    apply Additive.toMul.injective
    apply Units.ext
    simp
  map_add' q r := by
    apply Additive.toMul.injective
    apply Units.ext
    simp [add_mul,Complex.exp_add]

@[simp] theorem rationalExp_int (z : ℤ) : rationalExp (z : ℚ)=0 := by
  apply Additive.toMul.injective
  apply Units.ext
  change Complex.exp (((z : ℚ) : ℂ)*(2*Real.pi*Complex.I))=1
  simpa using Complex.exp_int_mul_two_pi_mul_I z

def quotientExp : Fractional →+ Additive ℂˣ :=
  QuotientAddGroup.lift (Int.castAddHom ℚ).range rationalExp (by
    rintro _ ⟨z,rfl⟩
    exact rationalExp_int z)

@[simp] theorem quotientExp_mk (q : ℚ) : quotientExp (evaluate q)=rationalExp q := rfl

theorem fraction_value (a d : ℤ) :
    Additive.toMul (quotientExp (evaluate ((a : ℚ)/(d : ℚ))))=
      SignedComplexRootsR4.root d^a := by
  rw [quotientExp_mk]
  apply Units.ext
  simp only [Units.val_zpow_eq_zpow_val]
  change Complex.exp ((((a : ℚ)/(d : ℚ) : ℚ) : ℂ)*(2*Real.pi*Complex.I))=
    Complex.exp (2*Real.pi*Complex.I/(d : ℂ))^a
  rw [←Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem fraction_mem (p : ℕ) (a d : ℤ) (hd : d≠0) (hcop : d.natAbs.Coprime p) :
    Additive.toMul (quotientExp (evaluate ((a : ℚ)/(d : ℚ))))∈
      PrimeToRootConventionR4.primeToRoots p ℂˣ := by
  rw [fraction_value]
  apply (PrimeToRootConventionR4.primeToRoots p ℂˣ).zpow_mem
  exact ⟨d.natAbs,Int.natAbs_pos.mpr hd,hcop,SignedComplexRootsR4.root_pow_natAbs d hd⟩

variable (L : Type*) [Field L] (p : ℕ)
  (psi : SourceFiniteFieldConventionR5.Convention L p)

def sourceFraction (a d : ℤ) (hd : d≠0) (hcop : d.natAbs.Coprime p) : Lˣ :=
  psi.symm ⟨Additive.toMul (quotientExp (evaluate ((a : ℚ)/(d : ℚ)))),
    fraction_mem p a d hd hcop⟩

theorem sourceFraction_psi (a d : ℤ) (hd : d≠0) (hcop : d.natAbs.Coprime p) :
    (psi (sourceFraction L p psi a d hd hcop)).val=SignedComplexRootsR4.root d^a := by
  change (psi (psi.symm _)).val=_
  rw [psi.apply_symm_apply]
  exact fraction_value a d

end Feit.RationalFractionalRootsR8
