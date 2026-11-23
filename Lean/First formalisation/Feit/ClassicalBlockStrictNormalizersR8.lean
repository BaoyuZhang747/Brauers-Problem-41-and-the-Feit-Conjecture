import Feit.ClassicalBlockBaseSchemePointsR8
import Feit.SpecialLinearStrictLeviNormalizationR8
import Feit.HomogeneousQuotientTranslationsR8

/-! Actual strict subgroup automorphisms from the SAME original rational
Levi element. Both source and target normalization squares are constructed
from represented Levi conjugation; no normalizer premise remains. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ClassicalBlockStrictNormalizersR8
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockBaseSchemePointsR8
open SpecialLinearStrictAlgebraicR8 SpecialLinearStrictPolynomialR8
open HomogeneousQuotientTranslationsR8
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (D : BlockDatum F L)
local notation "v" => targetWeight (Fin D.n) D.weight D.graph D.permutation

def source (x : rationalGroup F L D true) : CategoryTheory.Aut (strictGroup L (Fin D.n) D.weight) :=
  SpecialLinearStrictLeviNormalizationR8.automorphism L (Fin D.n) D.weight (lowerPoint F L D x)

def target (x : rationalGroup F L D true) : CategoryTheory.Aut (strictGroup L (Fin D.n) v) :=
  SpecialLinearStrictLeviNormalizationR8.automorphism L (Fin D.n) v (targetPoint F L D x)

theorem source_normalizes (x : rationalGroup F L D true) :
    Normalizes L (i:=inclusion L (Fin D.n) D.weight)
      (rationalPoint F L D true x) (source F L D x).hom := by
  unfold Normalizes source
  have hh := SpecialLinearStrictLeviNormalizationR8.conjugation_square
    L (Fin D.n) D.weight (lowerPoint F L D x)
  change _ = _ at hh
  simpa only [SpecialLinearStrictLeviNormalizationR8.ambientPoint,lowerPoint_inclusion]
    using hh

theorem target_normalizes (x : rationalGroup F L D true) :
    Normalizes L (i:=inclusion L (Fin D.n) v)
      (rationalPoint F L D true x) (target F L D x).hom := by
  unfold Normalizes target
  have hh := SpecialLinearStrictLeviNormalizationR8.conjugation_square
    L (Fin D.n) v (targetPoint F L D x)
  change _ = _ at hh
  simpa only [SpecialLinearStrictLeviNormalizationR8.ambientPoint,targetPoint_inclusion]
    using hh
end Feit.ClassicalBlockStrictNormalizersR8
