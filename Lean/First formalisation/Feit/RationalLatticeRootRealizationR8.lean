import Feit.RationalFractionalRootsR8
import Feit.RationalLatticeDenominatorR8

/-! The actual lattice cokernel pairing evaluated in complex roots, and
its values pulled back along the supplied source convention only after
the signed denominator has been proved prime to the characteristic. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.RationalLatticeRootRealizationR8
open RationalLatticeFractionalRealizationR8 RationalFractionalRootsR8
open RationalLatticeDenominatorR8
variable (X Y : Type*) [AddCommGroup X] [AddCommGroup Y]
variable (p : X →+ Y →+ ℤ) (f : AddMonoid.End X) (g : AddMonoid.End Y)
  (m : ℕ) (c : ℤ) (hc : (c : ℚ)≠1) (hperiod : f^m=c • (1 : AddMonoid.End X))
  (hadj : ∀x y,p (f x) y=p x (g y))

def complexPair : (X ⧸ (f-1).range) →+ (Y ⧸ (g-1).range) →+ Additive ℂˣ where
  toFun x := quotientExp.comp (quotientPair X Y p f g m c hc hperiod hadj x)
  map_zero' := by ext y; simp
  map_add' x z := by ext y; simp [map_add]

theorem complexPair_mk (x : X) (y : Y) :
    Additive.toMul (complexPair X Y p f g m c hc hperiod hadj
      (QuotientAddGroup.mk' (f-1).range x) (QuotientAddGroup.mk' (g-1).range y))=
      SignedComplexRootsR4.root (c-1)^(p (numerator X f m x) y) := by
  change Additive.toMul (quotientExp (evaluate
    (RationalLatticePairingR8.pairing X Y p
      ((RationalLatticeOperatorsR8.differenceEquiv X f m c hc hperiod).symm
        (RationalLatticeOperatorsR8.integral X x))
      (RationalLatticeOperatorsR8.integral Y y))))=_
  rw [pairing_inverse_integral]
  have he : (c : ℚ)-1=((c-1 : ℤ) : ℚ) := by simp
  rw [he]
  exact fraction_value _ _

theorem complexPair_mem (ell : ℕ) (hcop : (c-1).natAbs.Coprime ell)
    (x : X ⧸ (f-1).range) (y : Y ⧸ (g-1).range) :
    Additive.toMul (complexPair X Y p f g m c hc hperiod hadj x y)∈
      PrimeToRootConventionR4.primeToRoots ell ℂˣ := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (f-1).range x
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (g-1).range y
  rw [complexPair_mk]
  have hd : c-1≠0 := sub_ne_zero.mpr (by exact_mod_cast hc)
  rw [←fraction_value]
  exact fraction_mem ell _ (c-1) hd hcop

variable (L : Type*) [Field L] (ell : ℕ)
  (psi : SourceFiniteFieldConventionR5.Convention L ell)
  (hcop : (c-1).natAbs.Coprime ell)

def sourceValue (x : X ⧸ (f-1).range) (y : Y ⧸ (g-1).range) : Lˣ :=
  psi.symm ⟨Additive.toMul (complexPair X Y p f g m c hc hperiod hadj x y),
    complexPair_mem X Y p f g m c hc hperiod hadj ell hcop x y⟩

theorem sourceValue_psi (x : X ⧸ (f-1).range) (y : Y ⧸ (g-1).range) :
    (psi (sourceValue X Y p f g m c hc hperiod hadj L ell psi hcop x y)).val=
      Additive.toMul (complexPair X Y p f g m c hc hperiod hadj x y) := by
  change (psi (psi.symm _)).val=_
  rw [psi.apply_symm_apply]

theorem sourceValue_mk (x : X) (y : Y) :
    (psi (sourceValue X Y p f g m c hc hperiod hadj L ell psi hcop
      (QuotientAddGroup.mk' (f-1).range x) (QuotientAddGroup.mk' (g-1).range y))).val=
      SignedComplexRootsR4.root (c-1)^(p (numerator X f m x) y) := by
  rw [sourceValue_psi,complexPair_mk]

end Feit.RationalLatticeRootRealizationR8
