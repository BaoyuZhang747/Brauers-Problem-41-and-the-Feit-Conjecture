import Feit.HomogeneousLangGeometryR8
import Feit.SpecialLinearPolynomialQuotientR8

/-! Actual split-SL Lang geometry for the literal polynomial
Frobenius/graph/permutation word and the two constructed strict quotients.
All finite-type, affine, reduced and closed-subgroup hypotheses are derived.
Only the two registered universal old geometric inputs remain explicit.
The target strict subgroup is named independently; its identification with
the schematic image of the source subgroup is a separate theorem.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SpecialLinearLangGeometryR8
open SpecialLinearStrictAlgebraicR8 SpecialLinearStrictQuotientR8
open SpecialLinearStrictPolynomialR8
variable (K I : Type) [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime] [CharP K p]
variable (w : I → ℤ) (r : ℕ) (b : Bool) (e : Equiv.Perm I) (i₀ : I)
variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement K)
variable (hOrbit : ReducedOrbitImmersionInputR8.Statement K)

def geometry : ClassicalCompactSupportInterfaceR8.Geometry K :=
  HomogeneousLangGeometryR8.geometry K
    (inclusion K I w) (inclusion K I (targetWeight I w b e))
    (inclusion_isClosedImmersion K I w)
    (inclusion_isClosedImmersion K I (targetWeight I w b e))
    (ambient_locallyOfFiniteType K I) (ambient_quasiCompact K I)
    (ambient_isAffine K I) (SpecialLinearPolynomialQuotientR8.ambient_reduced K I i₀)
    hQuotient hOrbit (quotientData K I w hQuotient)
    (quotientData K I (targetWeight I w b e) hQuotient)
    (SpecialLinearPolynomialSchemeR8.word K I p r b e)
    (SpecialLinearStrictPolynomialSchemeR8.word K I p w r b e)
    (SpecialLinearStrictPolynomialSchemeR8.inclusion_square K I p w r b e)

end Feit.SpecialLinearLangGeometryR8
