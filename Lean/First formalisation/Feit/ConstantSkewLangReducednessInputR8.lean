import Feit.ConstantSkewSpecialLinearLangR8
import Feit.ImportedAlgebraicGeometryIdealSheafSubschemeR6

/-! UNAPPROVED DEFINITION-ONLY PROPOSAL: no inhabitant or consumer.
This exact canonical-product reducedness clause is undergoing type and
source checks. The literal head automorphism square, full radical and
SAME-Levi schematic images, finite algebraic base, and positive product
polynomial-Frobenius identity remain inside the proposition. Historical
single-SL reducedness inputs are unchanged. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ConstantSkewLangReducednessInputR8
open ConstantSkewSpecialLinearLangR8 AlgebraicHomogeneousQuotientStatementR8

variable (F L I : Type) [Field F] [Field L] [Fintype I] [DecidableEq I]

/-- Only the literal canonical constant-product locus is the output target.
All domain and geometric recognition hypotheses occur inside the proposition. -/
def Statement : Prop :=
  ∀ (_hfinite : Finite F) (hAlgebra : Algebra F L),
  letI := hAlgebra
  ∀ (_hAlgebraic : Algebra.IsAlgebraic F L) (hclosed : IsAlgClosed L)
    (p : ℕ) (hp : p.Prime) (hchar : CharP L p),
  letI := hclosed
  letI : Fact p.Prime := ⟨hp⟩
  letI := hchar
  ∀ (w : I → ℤ) (k : ℕ) (b : Bool) (e : Equiv.Perm I)
    (Y C0 : Matrix.GeneralLinearGroup I L) (r : ℕ) (_i₀ : I),
  0 < k →
  ∀ (sigma : Aut (ambient L I))
    (u1 : Aut (radical L I w b e 1)),
  radicalInclusion L I p w k b e Y C0 1 ≫ sigma.inv =
    u1.inv ≫ radicalInclusion L I p w k b e Y C0 1 →
  ∀ (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
    (Q : QuotientData L (∏ᶜ ambientFactors L I r) (∏ᶜ radicalFactors L I w b e r)
      (constantInclusion L I p w k b e Y C0 r))
    (T : QuotientData L (∏ᶜ ambientFactors L I r) (∏ᶜ imageFactors L I w b e r)
      (imageInclusion L I p w k b e Y C0 r sigma)),
  ((constantInclusion L I p w k b e Y C0 r ≫
      skewWord L I p k b e Y r sigma).hom.hom.left).ker =
    (imageInclusion L I p w k b e Y C0 r sigma).hom.hom.left.ker →
  ((leviInclusion L I w C0 r ≫ skewWord L I p k b e Y r sigma).hom.hom.left).ker =
    (leviInclusion L I w C0 r).hom.hom.left.ker →
  ∀ (m t : ℕ), 0 < m → 0 < t →
    (skewWord L I p k b e Y r sigma) ^ m = productPower L I p r t →
    IsReduced (locus L I p w k b e Y C0 r sigma hQuotient Q T).left

end Feit.ConstantSkewLangReducednessInputR8
