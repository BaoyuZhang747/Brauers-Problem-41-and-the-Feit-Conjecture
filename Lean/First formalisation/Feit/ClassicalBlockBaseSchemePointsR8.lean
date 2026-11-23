import Feit.ClassicalBlockTargetLeviPointsR8
import Feit.AlgebraicSchemeBasePointsR8
import Feit.SpecialLinearStrictAlgebraicR8

/-! Original rational matrices as points of the identity base. The only
coordinate change is the canonical identity-on-schemes base isomorphism;
both represented Levi inclusions retain precisely the same rational matrix. -/
noncomputable section
set_option quotPrecheck false
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ClassicalBlockBaseSchemePointsR8
open ClassicalBlockRationalDLInterfaceR7 AlgebraicSchemeActionR8
open SpecialLinearStrictPolynomialR8
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (D : BlockDatum F L)
local notation "G" => SpecialLinearStrictAlgebraicR8.ambientGroup L (Fin D.n)
local notation "v" => targetWeight (Fin D.n) D.weight D.graph D.permutation
local notation "Zw" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin D.n) D.weight
local notation "Zv" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin D.n) v

def rationalPoint (lower : Bool) : rationalGroup F L D lower →* (base L ⟶ (G).X) :=
  (AlgebraicSchemeBasePointsR8.pointEquiv L G).toMonoidHom.comp
    (ClassicalBlockRationalSchemePointsR8.rationalPoint F L D lower)

theorem rationalPoint_left (lower : Bool) (x : rationalGroup F L D lower) :
    (rationalPoint F L D lower x).left=
      (ClassicalBlockRationalSchemePointsR8.rationalPoint F L D lower x).left :=
  AlgebraicSchemeBasePointsR8.pointEquiv_left L G _

theorem rationalPoint_injective (lower : Bool) : Function.Injective (rationalPoint F L D lower) :=
  (AlgebraicSchemeBasePointsR8.pointEquiv L G).injective.comp
    (ClassicalBlockRationalSchemePointsR8.rationalPoint_injective F L D lower)

theorem rationalPoint_fixed (p : ℕ) [Fact p.Prime] [CharP L p]
    (f : ℕ) (hq : Nat.card F=p^f) (lower : Bool) (x : rationalGroup F L D lower) :
    rationalPoint F L D lower x ≫
      (SpecialLinearPolynomialSchemeR8.word L (Fin D.n) p f D.graph D.permutation).hom.hom=
    rationalPoint F L D lower x := by
  change AlgebraicSchemeBasePointsR8.pointEquiv L G _ ≫ _ = _
  rw [←AlgebraicSchemeBasePointsR8.pointEquiv_natural,
    ClassicalBlockRationalSchemePointsR8.rationalPoint_fixed F L D p f hq lower x]
  rfl

def lowerPoint : rationalGroup F L D true →* (base L ⟶ (Zw).X) :=
  (AlgebraicSchemeBasePointsR8.pointEquiv L Zw).toMonoidHom.comp
    (ClassicalBlockRationalSchemePointsR8.lowerPoint F L D)

def targetPoint : rationalGroup F L D true →* (base L ⟶ (Zv).X) :=
  (AlgebraicSchemeBasePointsR8.pointEquiv L Zv).toMonoidHom.comp
    (ClassicalBlockTargetLeviPointsR8.targetPoint F L D)

theorem lowerPoint_inclusion (x : rationalGroup F L D true) :
    lowerPoint F L D x ≫ (SpecialLinearAmbientSchemeR6.ambientInclusion
      L (Fin D.n) D.weight).hom.hom=rationalPoint F L D true x := by
  change AlgebraicSchemeBasePointsR8.pointEquiv L Zw _ ≫ _ = _
  rw [←AlgebraicSchemeBasePointsR8.pointEquiv_natural,
    ClassicalBlockRationalSchemePointsR8.lowerPoint_inclusion]
  rfl

theorem targetPoint_inclusion (x : rationalGroup F L D true) :
    targetPoint F L D x ≫ (SpecialLinearAmbientSchemeR6.ambientInclusion
      L (Fin D.n) v).hom.hom=rationalPoint F L D true x := by
  change AlgebraicSchemeBasePointsR8.pointEquiv L Zv _ ≫ _ = _
  rw [←AlgebraicSchemeBasePointsR8.pointEquiv_natural,
    ClassicalBlockTargetLeviPointsR8.targetPoint_inclusion]
  rfl
end Feit.ClassicalBlockBaseSchemePointsR8
