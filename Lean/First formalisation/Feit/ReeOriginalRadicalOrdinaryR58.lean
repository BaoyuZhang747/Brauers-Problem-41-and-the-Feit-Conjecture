import Feit.ReeOriginalNormalizedOrdinaryR58
import Feit.EvenDOriginalLeviRadicalActionR57

/-! Ordinary comparison on the SAME normalized original Levi range, with its
radical action constructed from the existing parabolic data. The original
normality and closed inclusion supply cU and its normalization law; neither
is a separate input here. Original geometry and BDR comparison remain. -/
noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ReeOriginalRadicalOrdinaryR58
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeConjugatedFixedInclusionR12
open EvenDTrialityVaryingImagesR55 EvenDOriginalDLVarietyR57
open GeneralReductiveDLSourceR57 ClassicalCompactSupportInterfaceR8

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

variable {F0 k : Type} [Field F0] [Fintype F0] [Field k] [Algebra F0 k]
  (D : Data k) (F : End D.G)
  (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
  (E : ParabolicData (F := F0) D F hQuotient)
  (i : E.M ⟶ D.G) [Mono i.hom.hom]
  (hF : E.sigmaM ≫ i = i ≫ F)
  (h : base k ⟶ D.G.X) (hf : pointEnd k F h = h)
  (r : ℕ) (hpower : D.psi ^ (r + 1) = F)
  (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)

local notation "j" => conjugatedFixedMap k i E.sigmaM F hF h hf

/-- The varying locus uses the action of the SAME Levi on the SAME radical. -/
def originalVarying :
    TrialityOriginalSkewSourceR50.SkewData k (fixedPoints k F) (j).range :=
  ReeOriginalNormalizedOrdinaryR58.originalVarying
    D F hQuotient E i hF h hf r hpower hProduct
    (EvenDOriginalLeviRadicalActionR57.leviRadical (F := F0) (K := k) D F hQuotient E)
    (EvenDOriginalLeviRadicalActionR57.leviRadical_normalizes
      (F := F0) (K := k) D F hQuotient E)

variable [IsAlgClosed k] [Algebra.IsAlgebraic F0 k]
local instance originalLowerFinite : Finite (fixedPoints k E.sigmaM) := E.finiteLower

/-- The ordinary equality and both original point laws require no supplied
radical automorphism or normalization proof. All other original data stay fixed. -/
theorem ordinary_on_original_range
    (hLevi : E.iM ≫ E.iP = conjugatedInclusion k i h)
    (hBackground : AlgebraicFppfBackgroundR56.Statement)
    (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
    (P : PublishedSource (F := F0) (K := k)) (hSource : ConstructionInput P)
    {p : ℕ} [CharP k p] (hp : p.Prime) (C : PublishedCompactSupport k p)
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (hOrdinary : OrdinaryInput P C) (ell : CoefficientPrime p)
    (beta : Irr (j).range) (n : fixedPoints k F) :
    letI : Finite (fixedPoints k F) := E.finiteUpper
    let V := originalVarying D F hQuotient E i hF h hf r hpower hProduct
    V.a n = n.val ∧ (∀ m : (j).range, V.b m = m.val.val) ∧
    FiniteBimoduleContractionR8.contract
      (eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData V).target ell
        (TrialityOriginalSkewSourceR50.comparisonData V).targetAction)
      (beta : (j).range → ℂ) n =
      (P.induction (originalModel D r F hpower hQuotient E)
        (VirtualFiberProduct.pullbackIrr
          (ReeOriginalNormalizedOrdinaryR58.originalLowerEquiv
            D F hQuotient E i hF h hf).symm beta).closureValue n : ℂ) := by
  letI : Finite (fixedPoints k F) := E.finiteUpper
  exact ReeOriginalNormalizedOrdinaryR58.ordinary_on_original_range
    D F hQuotient E i hF h hf hLevi r hpower hProduct
    (EvenDOriginalLeviRadicalActionR57.leviRadical (F := F0) (K := k) D F hQuotient E)
    (EvenDOriginalLeviRadicalActionR57.leviRadical_normalizes
      (F := F0) (K := k) D F hQuotient E)
    hBackground hDescent hOrbit P hSource hp C hSupport hIso hOrdinary ell beta n

end Feit.ReeOriginalRadicalOrdinaryR58
