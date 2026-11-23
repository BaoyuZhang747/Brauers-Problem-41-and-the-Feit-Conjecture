import Feit.SpecialLinearStrictAlgebraicR8
import Feit.AlgebraicHomogeneousQuotientStatementR8

/-! The actual homogeneous quotient of SL by its strict weighted triangular
subgroup. All algebraic-group hypotheses are derived from the existing
coordinate rings and closed inclusions. The sole external hypothesis is the
universal published quotient Statement registered in
resume8-homogeneous-quotient-input-registration.json (79b7a942).
There is no normality, all-algebra coset surjectivity, or Frobenius stability
assumption on the ordered subgroup.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SpecialLinearStrictQuotientR8
open SpecialLinearStrictAlgebraicR8 AlgebraicHomogeneousQuotientStatementR8
universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I] (w : I → ℤ)

theorem nonempty_quotient (hQuotient : Statement K) :
    Nonempty (QuotientData K (ambientGroup K I) (strictGroup K I w) (inclusion K I w)) :=
  hQuotient (ambientGroup K I) (strictGroup K I w) (inclusion K I w)
    (ambient_locallyOfFiniteType K I) (ambient_quasiCompact K I) (ambient_isAffine K I)
    (strict_locallyOfFiniteType K I w) (strict_quasiCompact K I w)
    (inclusion_isClosedImmersion K I w)

def quotientData (hQuotient : Statement K) :
    QuotientData K (ambientGroup K I) (strictGroup K I w) (inclusion K I w) :=
  Classical.choice (nonempty_quotient K I w hQuotient)

abbrev quotient (hQuotient : Statement K) := (quotientData K I w hQuotient).quotient
abbrev quotientMap (hQuotient : Statement K) := (quotientData K I w hQuotient).quotientMap

theorem quotient_locallyOfFiniteType (hQuotient : Statement K) :
    LocallyOfFiniteType (quotient K I w hQuotient).hom :=
  (quotientData K I w hQuotient).quotient_locallyOfFiniteType

theorem quotient_quasiCompact (hQuotient : Statement K) :
    QuasiCompact (quotient K I w hQuotient).hom :=
  (quotientData K I w hQuotient).quotient_quasiCompact

theorem quotient_closedDiagonal (hQuotient : Statement K) :
    IsClosedImmersion (pullback.diagonal (quotient K I w hQuotient).hom) :=
  (quotientData K I w hQuotient).quotient_closedDiagonal

theorem quotientMap_surjective (hQuotient : Statement K) :
    Surjective (quotientMap K I w hQuotient).left :=
  (quotientData K I w hQuotient).quotientMap_surjective

theorem quotientMap_stalkFlat (hQuotient : Statement K) :
    StalkFlat (quotientMap K I w hQuotient).left :=
  (quotientData K I w hQuotient).quotientMap_stalkFlat

end Feit.SpecialLinearStrictQuotientR8
