import Feit.RationalLatticeSourcePointsR8

/-! Fractional pairing transport for an actual integral difference square.
The two maps u and v may differ: this is the form Q(L-1)=(B-1)pr0
in the manuscript. No integral forward arrow is inverted. -/
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Feit.RationalLatticeDifferenceSquareR9
open RationalLatticeOperatorsR8 RationalLatticePairingR8
open RationalLatticeFractionalRealizationR8 RationalLatticeRootRealizationR8
open RationalLatticeSourcePointsR8
variable (X X' : Type*) [AddCommGroup X] [AddCommGroup X']
  (f : AddMonoid.End X) (f' : AddMonoid.End X') (u v : X →+ X')
  (hsq : ∀ x, u ((f-1) x) = (f'-1) (v x))
  (m n : ℕ) (c d : ℤ) (hc : (c : ℚ)≠1) (hd : (d : ℚ)≠1)
  (hp : f^m=c • (1 : AddMonoid.End X))
  (hp' : f'^n=d • (1 : AddMonoid.End X'))

include hsq in
theorem rational_square (z : RationalSpace X) :
    extension X X' u (differenceEquiv X f m c hc hp z) =
      differenceEquiv X' f' n d hd hp' (extension X X' v z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul q x =>
    change extension X X' u (extension X X f (q ⊗ₜ[ℤ] x)-q ⊗ₜ[ℤ] x) =
      extension X' X' f' (extension X X' v (q ⊗ₜ[ℤ] x))-
        extension X X' v (q ⊗ₜ[ℤ] x)
    have hx := hsq x
    change u (f x-x) = f' (v x)-v x at hx
    rw [map_sub] at hx
    simp only [map_sub,extension_tmul]
    rw [←TensorProduct.tmul_sub,←TensorProduct.tmul_sub,hx]
  | add z w hz hw => simp only [map_add,hz,hw]

include hsq in
theorem inverse_square (x : X) :
    extension X X' v ((differenceEquiv X f m c hc hp).symm (integral X x)) =
      (differenceEquiv X' f' n d hd hp').symm (integral X' (u x)) := by
  apply (differenceEquiv X' f' n d hd hp').injective
  rw [←rational_square X X' f f' u v hsq m n c d hc hd hp hp',
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,extension_integral]

def cokernelMap : (X ⧸ (f-1).range) →+ (X' ⧸ (f'-1).range) :=
  QuotientAddGroup.map _ _ u (by
    rintro _ ⟨x,rfl⟩
    exact ⟨v x,(hsq x).symm⟩)

@[simp] theorem cokernelMap_mk (x : X) :
    cokernelMap X X' f f' u v hsq (QuotientAddGroup.mk' (f-1).range x) =
      QuotientAddGroup.mk' (f'-1).range (u x) := rfl

variable (Y Y' : Type*) [AddCommGroup Y] [AddCommGroup Y']
  (p : X →+ Y →+ ℤ) (p' : X' →+ Y' →+ ℤ) (w : Y' →+ Y)
  (hpair : ∀ x y, p x (w y)=p' (v x) y)

include hpair in
theorem rational_pairing_square (z : RationalSpace X) (y : Y') :
    pairing X Y p z (integral Y (w y)) =
      pairing X' Y' p' (extension X X' v z) (integral Y' y) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul q x =>
    change pairing X Y p (q ⊗ₜ[ℤ] x) (1 ⊗ₜ[ℤ] (w y)) =
      pairing X' Y' p' (q ⊗ₜ[ℤ] (v x)) (1 ⊗ₜ[ℤ] y)
    rw [pairing_tmul,pairing_tmul,hpair]
  | add z t hz ht => simp only [map_add,LinearMap.add_apply,hz,ht]

variable (g : AddMonoid.End Y) (g' : AddMonoid.End Y')
  (hadj : ∀ x y,p (f x) y=p x (g y))
  (hadj' : ∀ x y,p' (f' x) y=p' x (g' y))

include hpair in
theorem quotient_pairing_square (x : X ⧸ (f-1).range) (y : Y') :
    quotientPair X Y p f g m c hc hp hadj x (QuotientAddGroup.mk' (g-1).range (w y)) =
      quotientPair X' Y' p' f' g' n d hd hp' hadj'
        (cokernelMap X X' f f' u v hsq x) (QuotientAddGroup.mk' (g'-1).range y) := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (f-1).range x
  rw [cokernelMap_mk,quotientPair_mk,quotientPair_mk,
    rational_pairing_square X X' v Y Y' p p' w hpair,
    inverse_square X X' f f' u v hsq m n c d hc hd hp hp']

variable (L : Type*) [Field L] (ell : ℕ)
  (psi : SourceFiniteFieldConventionR5.Convention L ell)
  (hcop : (c-1).natAbs.Coprime ell) (hcop' : (d-1).natAbs.Coprime ell)

include hpair in
theorem points_square (x : X ⧸ (f-1).range) (y : Y') :
    points X Y p f g m c hc hp hadj L ell psi hcop x (w y) =
      points X' Y' p' f' g' n d hd hp' hadj' L ell psi hcop'
        (cokernelMap X X' f f' u v hsq x) y := by
  apply Additive.toMul.injective
  apply psi.injective
  apply Subtype.ext
  change (psi (sourceValue X Y p f g m c hc hp hadj L ell psi hcop
    x (QuotientAddGroup.mk' (g-1).range (w y)))).val =
    (psi (sourceValue X' Y' p' f' g' n d hd hp' hadj' L ell psi hcop'
      (cokernelMap X X' f f' u v hsq x) (QuotientAddGroup.mk' (g'-1).range y))).val
  rw [sourceValue_psi,sourceValue_psi]
  change Additive.toMul (RationalFractionalRootsR8.quotientExp (_)) =
    Additive.toMul (RationalFractionalRootsR8.quotientExp (_))
  rw [quotient_pairing_square X X' f f' u v hsq m n c d hc hd hp hp'
    Y Y' p p' w hpair g g' hadj hadj']

end Feit.RationalLatticeDifferenceSquareR9
