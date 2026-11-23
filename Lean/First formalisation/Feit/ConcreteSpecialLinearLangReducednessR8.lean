import Feit.SpecialLinearLangGeometryR8
import Feit.ImportedAlgebraicGeometryIdealSheafSubschemeR6

/-! PROPOSED, UNAPPROVED classical geometric input. Definition only.
No inhabitant or consumer is provided. The target is the independently
constructed canonical SL quotient/orbit pullback. The source interpretation
is CE7.2(i) with the strict root-coordinate verification in proof7.3(ii).
Actual schematic image and positive scheme-Frobenius iterate are hypotheses;
neither is inferred from a pointwise inclusion. Full intersection recognition
and the exact classical source domain require independent pre-use review.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ConcreteSpecialLinearLangReducednessR8

variable (K I : Type) [Field K] [Fintype I] [DecidableEq I]

/-- Narrow old reducedness consequence for the literal canonical SL Lang locus.
The geometric source hypotheses are inside this proposition, so unused
section-variable erasure cannot remove them. -/
def Statement : Prop :=
  ∀ (hclosed : IsAlgClosed K) (p : ℕ) (hp : p.Prime) (hchar : CharP K p),
  letI := hclosed
  letI : Fact p.Prime := ⟨hp⟩
  letI := hchar
  ∀ (w : I → ℤ) (r : ℕ) (b : Bool) (e : Equiv.Perm I) (i₀ : I),
  0 < r →
  ∀ (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement K)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement K),
  ((SpecialLinearStrictAlgebraicR8.inclusion K I w ≫
      SpecialLinearPolynomialSchemeR8.word K I p r b e).hom.hom.left).ker =
    (SpecialLinearStrictAlgebraicR8.inclusion K I
      (SpecialLinearStrictPolynomialR8.targetWeight I w b e)).hom.hom.left.ker →
  ∀ (m t : ℕ), 0 < m → 0 < t →
    (End.of (SpecialLinearPolynomialSchemeR8.word K I p r b e)) ^ m =
      End.of (SpecialLinearPolynomialSchemeR8.power K I p t) →
    AlgebraicGeometry.IsReduced
      (SpecialLinearLangGeometryR8.geometry K I p w r b e i₀
        hQuotient hOrbit).obj.left

end Feit.ConcreteSpecialLinearLangReducednessR8
