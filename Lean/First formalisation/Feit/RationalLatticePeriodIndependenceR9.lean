import Feit.RationalLatticeSourcePointsR8

/-! The actual fractional pairing and SAME-psi points do not depend on
which valid scalar period is used to construct the rational inverse.
This permits common-period choices in subsequent native inclusion maps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.RationalLatticePeriodIndependenceR9
open RationalLatticeOperatorsR8 RationalLatticeFractionalRealizationR8
open RationalLatticeRootRealizationR8 RationalLatticeSourcePointsR8
variable (X : Type*) [AddCommGroup X] (f : AddMonoid.End X)
  (m n : ℕ) (c d : ℤ) (hc : (c : ℚ) ≠ 1) (hd : (d : ℚ) ≠ 1)
  (hperiod : f^m = c • (1 : AddMonoid.End X))
  (hperiod' : f^n = d • (1 : AddMonoid.End X))

theorem differenceEquiv_eq :
    differenceEquiv X f m c hc hperiod = differenceEquiv X f n d hd hperiod' := by
  apply LinearEquiv.ext
  intro x
  rfl

variable (Y : Type*) [AddCommGroup Y] (p : X →+ Y →+ ℤ)
  (g : AddMonoid.End Y) (hadj : ∀ x y, p (f x) y = p x (g y))

theorem quotientPair_eq :
    quotientPair X Y p f g m c hc hperiod hadj =
      quotientPair X Y p f g n d hd hperiod' hadj := by
  apply AddMonoidHom.ext
  intro x
  apply AddMonoidHom.ext
  intro y
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (f-1).range x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (g-1).range y
  rw [quotientPair_mk, quotientPair_mk,
    differenceEquiv_eq X f m n c d hc hd hperiod hperiod']

theorem complexPair_eq :
    complexPair X Y p f g m c hc hperiod hadj =
      complexPair X Y p f g n d hd hperiod' hadj := by
  apply AddMonoidHom.ext
  intro x
  apply AddMonoidHom.ext
  intro y
  change RationalFractionalRootsR8.quotientExp (quotientPair X Y p f g m c hc hperiod hadj x y) =
    RationalFractionalRootsR8.quotientExp (quotientPair X Y p f g n d hd hperiod' hadj x y)
  rw [quotientPair_eq X f m n c d hc hd hperiod hperiod' Y p g hadj]

variable (L : Type*) [Field L] (ell : ℕ)
  (psi : SourceFiniteFieldConventionR5.Convention L ell)
  (hcop : (c-1).natAbs.Coprime ell) (hcop' : (d-1).natAbs.Coprime ell)

theorem points_eq :
    points X Y p f g m c hc hperiod hadj L ell psi hcop =
      points X Y p f g n d hd hperiod' hadj L ell psi hcop' := by
  apply AddMonoidHom.ext
  intro x
  apply AddMonoidHom.ext
  intro y
  apply Additive.toMul.injective
  apply psi.injective
  apply Subtype.ext
  change (psi (sourceValue X Y p f g m c hc hperiod hadj L ell psi hcop
    x (QuotientAddGroup.mk' (g-1).range y))).val =
    (psi (sourceValue X Y p f g n d hd hperiod' hadj L ell psi hcop'
    x (QuotientAddGroup.mk' (g-1).range y))).val
  rw [sourceValue_psi, sourceValue_psi,
    complexPair_eq X f m n c d hc hd hperiod hperiod' Y p g hadj]

end Feit.RationalLatticePeriodIndependenceR9
