import Feit.RationalLatticeRootRealizationR8

/-! The literal SAME-psi character of the opposite lattice obtained from
each class in the original difference cokernel. The opposite fixed-point
equation is derived from its quotient relation. No assertion of exhaustivity
or geometric torus recognition is contained here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.RationalLatticeSourcePointsR8
open RationalLatticeRootRealizationR8 RationalLatticeDenominatorR8
variable (X Y : Type*) [AddCommGroup X] [AddCommGroup Y]
variable (p : X →+ Y →+ ℤ) (f : AddMonoid.End X) (g : AddMonoid.End Y)
  (m : ℕ) (c : ℤ) (hc : (c : ℚ)≠1) (hperiod : f^m=c • (1 : AddMonoid.End X))
  (hadj : ∀x y,p (f x) y=p x (g y))
  (L : Type*) [Field L] (ell : ℕ)
  (psi : SourceFiniteFieldConventionR5.Convention L ell)
  (hcop : (c-1).natAbs.Coprime ell)

local notation "value" => sourceValue X Y p f g m c hc hperiod hadj L ell psi hcop
local notation "pairC" => complexPair X Y p f g m c hc hperiod hadj

theorem value_zero_right (x : X ⧸ (f-1).range) : value x 0=1 := by
  apply psi.injective
  apply Subtype.ext
  rw [sourceValue_psi,map_one]
  change Additive.toMul (pairC x 0)=1
  rw [map_zero]
  rfl

theorem value_add_right (x : X ⧸ (f-1).range) (y z : Y ⧸ (g-1).range) :
    value x (y+z)=value x y*value x z := by
  apply psi.injective
  apply Subtype.ext
  rw [map_mul]
  change (psi (value x (y+z))).val=(psi (value x y)).val*(psi (value x z)).val
  rw [sourceValue_psi,sourceValue_psi,sourceValue_psi,map_add]
  rfl

theorem value_zero_left (y : Y ⧸ (g-1).range) : value 0 y=1 := by
  apply psi.injective
  apply Subtype.ext
  rw [sourceValue_psi,map_one]
  change Additive.toMul (pairC 0 y)=1
  rw [map_zero]
  rfl

theorem value_add_left (x z : X ⧸ (f-1).range) (y : Y ⧸ (g-1).range) :
    value (x+z) y=value x y*value z y := by
  apply psi.injective
  apply Subtype.ext
  rw [map_mul]
  change (psi (value (x+z) y)).val=(psi (value x y)).val*(psi (value z y)).val
  rw [sourceValue_psi,sourceValue_psi,sourceValue_psi,map_add,AddMonoidHom.add_apply]
  rfl

def points : (X ⧸ (f-1).range) →+ Y →+ Additive Lˣ where
  toFun x :=
    { toFun := fun y=>Additive.ofMul (value x (QuotientAddGroup.mk' (g-1).range y))
      map_zero' := by
        rw [map_zero,value_zero_right]
        rfl
      map_add' := by
        intro y z
        rw [map_add,value_add_right]
        rfl }
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    change Additive.ofMul (value 0 (QuotientAddGroup.mk' (g-1).range y))=0
    rw [value_zero_left]
    rfl
  map_add' x z := by
    apply AddMonoidHom.ext
    intro y
    change Additive.ofMul (value (x+z) (QuotientAddGroup.mk' (g-1).range y))=
      Additive.ofMul (value x (QuotientAddGroup.mk' (g-1).range y))+
        Additive.ofMul (value z (QuotientAddGroup.mk' (g-1).range y))
    rw [value_add_left]
    rfl

theorem points_fixed (x : X ⧸ (f-1).range) (y : Y) :
    points X Y p f g m c hc hperiod hadj L ell psi hcop x (g y)=
      points X Y p f g m c hc hperiod hadj L ell psi hcop x y := by
  have he : QuotientAddGroup.mk' (g-1).range (g y)=
      QuotientAddGroup.mk' (g-1).range y := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    exact ⟨y,rfl⟩
  change Additive.ofMul (value x (QuotientAddGroup.mk' (g-1).range (g y)))=
    Additive.ofMul (value x (QuotientAddGroup.mk' (g-1).range y))
  rw [he]

theorem points_mk_psi (x : X) (y : Y) :
    (psi (Additive.toMul (points X Y p f g m c hc hperiod hadj L ell psi hcop
      (QuotientAddGroup.mk' (f-1).range x) y))).val=
      SignedComplexRootsR4.root (c-1)^(p (numerator X f m x) y) :=
  sourceValue_mk X Y p f g m c hc hperiod hadj L ell psi hcop x y

end Feit.RationalLatticeSourcePointsR8
