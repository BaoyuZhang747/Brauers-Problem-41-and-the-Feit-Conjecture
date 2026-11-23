import Feit.ClassicalBlockPolynomialFrobeniusR8

/-! Literal original rational N and M as L-points of the represented SL
scheme. The lower group lands in the SAME represented weight centralizer,
and both finite groups are fixed by the genuine polynomial scheme word. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ClassicalBlockRationalSchemePointsR8
open ClassicalBlockRationalDLInterfaceR7 SpecialLinearAmbientSchemeR6
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (D : BlockDatum F L)
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin D.n) (fun _=>0)
local notation "A" => CommAlgCat.of L L

def rationalInclusion (lower : Bool) :
    rationalGroup F L D lower →* primal F L D.toFrobeniusDatum :=
  Subgroup.inclusion (by
    cases lower
    · exact le_rfl
    · exact inf_le_left)

def primalSpecial : primal F L D.toFrobeniusDatum →* SpecialLinearGroup (Fin D.n) L where
  toFun x := ⟨x.val.val,congrArg Units.val x.property.1⟩
  map_one' := Subtype.ext rfl
  map_mul' x y := Subtype.ext rfl

def rationalPoint (lower : Bool) : rationalGroup F L D lower →* ((algSpec (CommRingCat.of L)).obj (op A) ⟶ (G).X) :=
  (ambientPointEquiv L (Fin D.n) A).symm.toMonoidHom.comp
    ((primalSpecial F L D).comp (rationalInclusion F L D lower))

theorem rationalPoint_matrix (lower : Bool) (x : rationalGroup F L D lower) :
    SpecialLinearGroup.toGL (ambientPointEquiv L (Fin D.n) A
      (rationalPoint F L D lower x))=x.val := by
  change SpecialLinearGroup.toGL (ambientPointEquiv L (Fin D.n) A
    ((ambientPointEquiv L (Fin D.n) A).symm _))=_
  rw [MulEquiv.apply_symm_apply]
  exact Units.ext rfl

theorem rationalPoint_injective (lower : Bool) :
    Function.Injective (rationalPoint F L D lower) := by
  intro x y h
  apply Subtype.ext
  rw [←rationalPoint_matrix F L D lower x,←rationalPoint_matrix F L D lower y,h]

theorem rationalPoint_fixed (p : ℕ) [Fact p.Prime] [CharP L p]
    (f : ℕ) (hq : Nat.card F=p^f) (lower : Bool) (x : rationalGroup F L D lower) :
    rationalPoint F L D lower x ≫
      (SpecialLinearPolynomialSchemeR8.word L (Fin D.n) p f D.graph D.permutation).hom.hom=
    rationalPoint F L D lower x := by
  apply (ClassicalBlockPolynomialFrobeniusR8.fixed_point_iff F L p f hq D.n
    D.permutation D.graph _).mpr
  rw [rationalPoint_matrix]
  exact (rationalInclusion F L D lower x).property.2

theorem lowerPoint_mem (x : rationalGroup F L D true) :
    ambientPointEquiv L (Fin D.n) A (rationalPoint F L D true x) ∈
      SpecialLinearWeightBlocksR6.specialCentralizer (Fin D.n) D.weight L := by
  change SpecialLinearGroup.toGL (ambientPointEquiv L (Fin D.n) A
    (rationalPoint F L D true x)) ∈
      GeneralLinearWeightCentralizerR6.centralizer (Fin D.n) D.weight L
  rw [rationalPoint_matrix]
  exact x.property.2

def lowerSpecial : rationalGroup F L D true →*
    SpecialLinearWeightBlocksR6.specialCentralizer (Fin D.n) D.weight L where
  toFun x := ⟨ambientPointEquiv L (Fin D.n) A (rationalPoint F L D true x),
    lowerPoint_mem F L D x⟩
  map_one' := Subtype.ext (map_one
    ((ambientPointEquiv L (Fin D.n) A).toMonoidHom.comp (rationalPoint F L D true)))
  map_mul' x y := Subtype.ext (map_mul
    ((ambientPointEquiv L (Fin D.n) A).toMonoidHom.comp (rationalPoint F L D true)) x y)

def lowerPoint : rationalGroup F L D true →*
    ((algSpec (CommRingCat.of L)).obj (op A) ⟶ (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin D.n) D.weight).X) :=
  (SpecialLinearCentralizerSchemeR6.pointEquiv L (Fin D.n) D.weight A).symm.toMonoidHom.comp
    (lowerSpecial F L D)

theorem lowerPoint_inclusion (x : rationalGroup F L D true) :
    lowerPoint F L D x ≫ (ambientInclusion L (Fin D.n) D.weight).hom.hom=
      rationalPoint F L D true x := by
  apply (ambientPointEquiv L (Fin D.n) A).injective
  rw [ambientPointEquiv_inclusion]
  change (SpecialLinearCentralizerSchemeR6.pointEquiv L (Fin D.n) D.weight A
    ((SpecialLinearCentralizerSchemeR6.pointEquiv L (Fin D.n) D.weight A).symm _)).val=_
  rw [MulEquiv.apply_symm_apply]
  rfl
end Feit.ClassicalBlockRationalSchemePointsR8
