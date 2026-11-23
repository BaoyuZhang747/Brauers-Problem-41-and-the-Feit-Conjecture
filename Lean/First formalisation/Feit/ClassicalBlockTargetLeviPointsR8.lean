import Feit.ClassicalBlockRationalSchemePointsR8
import Feit.SpecialLinearStrictPolynomialR8

/-! The SAME rational lower element belongs to both actual represented
Levi groups of the source and signed/permuted target flags. This follows
from the original equality-fiber condition, without any second rational
point, ordered-flag stability, or normalizer assumption. -/
noncomputable section
set_option quotPrecheck false
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ClassicalBlockTargetLeviPointsR8
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockRationalSchemePointsR8
open SpecialLinearAmbientSchemeR6 SpecialLinearStrictPolynomialR8
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (D : BlockDatum F L)
local notation "v" => targetWeight (Fin D.n) D.weight D.graph D.permutation
local notation "A" => CommAlgCat.of L L
local notation "S" => (algSpec (CommRingCat.of L)).obj (op A)

theorem target_fibers (i j : Fin D.n) : v i=v j ↔ D.weight i=D.weight j := by
  have hf := D.fibers (D.permutation.symm i) (D.permutation.symm j)
  simp only [Equiv.apply_symm_apply] at hf
  cases hb:D.graph <;> simpa [targetWeight,signedWeight,hb] using hf.symm

theorem targetPoint_mem (x : rationalGroup F L D true) :
    ambientPointEquiv L (Fin D.n) A (rationalPoint F L D true x) ∈
      SpecialLinearWeightBlocksR6.specialCentralizer (Fin D.n) v L := by
  apply (SpecialLinearWeightBlocksR6.mem_specialCentralizer (Fin D.n) v L _).mpr
  have hh := (SpecialLinearWeightBlocksR6.mem_specialCentralizer
    (Fin D.n) D.weight L _).mp (lowerPoint_mem F L D x)
  intro i j hij
  exact hh i j (fun he=>hij ((target_fibers F L D i j).mpr he))

def targetSpecial : rationalGroup F L D true →*
    SpecialLinearWeightBlocksR6.specialCentralizer (Fin D.n) v L where
  toFun x := ⟨ambientPointEquiv L (Fin D.n) A (rationalPoint F L D true x),
    targetPoint_mem F L D x⟩
  map_one' := Subtype.ext (map_one
    ((ambientPointEquiv L (Fin D.n) A).toMonoidHom.comp (rationalPoint F L D true)))
  map_mul' x y := Subtype.ext (map_mul
    ((ambientPointEquiv L (Fin D.n) A).toMonoidHom.comp (rationalPoint F L D true)) x y)

def targetPoint : rationalGroup F L D true →*
    (S ⟶ (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin D.n) v).X) :=
  (SpecialLinearCentralizerSchemeR6.pointEquiv L (Fin D.n) v A).symm.toMonoidHom.comp
    (targetSpecial F L D)

theorem targetPoint_inclusion (x : rationalGroup F L D true) :
    targetPoint F L D x ≫ (ambientInclusion L (Fin D.n) v).hom.hom=
      rationalPoint F L D true x := by
  apply (ambientPointEquiv L (Fin D.n) A).injective
  rw [ambientPointEquiv_inclusion]
  change (SpecialLinearCentralizerSchemeR6.pointEquiv L (Fin D.n) v A
    ((SpecialLinearCentralizerSchemeR6.pointEquiv L (Fin D.n) v A).symm _)).val=_
  rw [MulEquiv.apply_symm_apply]
  rfl
end Feit.ClassicalBlockTargetLeviPointsR8
