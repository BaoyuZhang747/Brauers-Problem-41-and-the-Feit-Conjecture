import Feit.EvenDOriginalDLOperatorR57
import Feit.GroupSchemeConjugatedFixedInclusionR12

/-! Ordinary comparison on the SAME normalized original Levi range.
The finite lower equivalence and both point maps are constructed from the
original injective conjugatedFixedMap, using the given rational Lang witness.
The algebraic parabolic must have exactly that conjugated Levi inclusion.
The original Ree/parabolic interpretation and separate normal-to-varying BDR
comparison remain explicit; no new normalized character or group is chosen. -/
noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ReeOriginalNormalizedOrdinaryR58
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeConjugatedFixedInclusionR12
open EvenDTrialityVaryingImagesR55 EvenDOriginalDLVarietyR57
open EvenDOriginalDLOrdinaryR57 EvenDOriginalDLOperatorR57
open GeneralReductiveDLSourceR57 ClassicalCompactSupportInterfaceR8
open HomogeneousQuotientTranslationsR8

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

local notation "j" => conjugatedFixedMap k i E.sigmaM F hF h hf

/-- The inverse range equivalence of the literal original conjugated inclusion. -/
def originalLowerEquiv : (j).range ≃* fixedPoints k E.sigmaM :=
  (MonoidHom.ofInjective
    (conjugatedFixedMap_injective k i E.sigmaM F hF h hf)).symm

/-- Its composite with the original inclusion is the actual subgroup point. -/
theorem originalLowerEquiv_map (m : (j).range) :
    j (originalLowerEquiv D F hQuotient E i hF h hf m) = m.val := by
  exact MonoidHom.apply_ofInjective_symm
    (conjugatedFixedMap_injective k i E.sigmaM F hF h hf) m

variable (hLevi : E.iM ≫ E.iP = conjugatedInclusion k i h)

include hLevi in
/-- The algebraic Levi square gives the exact finite lower point map. -/
theorem original_lower_point (m : (j).range) :
    lowerPoint (F := F0) (K := k) D F hQuotient E
      (originalLowerEquiv D F hQuotient E i hF h hf m) = m.val.val := by
  have hm := congrArg (fun x : fixedPoints k F => x.val)
    (originalLowerEquiv_map D F hQuotient E i hF h hf m)
  change (originalLowerEquiv D F hQuotient E i hF h hf m).val ≫
    (E.iM ≫ E.iP).hom.hom = m.val.val
  rw [hLevi]
  exact hm

variable (r : ℕ) (hpower : D.psi ^ (r + 1) = F)
  (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)
  (cU : fixedPoints k E.sigmaM → Aut D.U)
  (hcU : ∀ m, Normalizes k (i := D.i)
    (lowerPoint (F := F0) (K := k) D F hQuotient E m) (cU m).hom)

/-- Reindex the varying locus by the original fixed group and literal
conjugated subgroup. The next two laws identify its point maps. -/
def originalVarying :
    TrialityOriginalSkewSourceR50.SkewData k (fixedPoints k F) (j).range :=
  varying (F := F0) (K := k) D r F hpower hQuotient hProduct E cU hcU
    (MulEquiv.refl _) (originalLowerEquiv D F hQuotient E i hF h hf)

theorem originalVarying_upper (n : fixedPoints k F) :
    (originalVarying D F hQuotient E i hF h hf r hpower hProduct cU hcU).a n =
      n.val := by
  rfl

include hLevi in
theorem originalVarying_lower (m : (j).range) :
    (originalVarying D F hQuotient E i hF h hf r hpower hProduct cU hcU).b m =
      m.val.val := by
  exact original_lower_point D F hQuotient E i hF h hf hLevi m

variable [IsAlgClosed k] [Algebra.IsAlgebraic F0 k]
local instance originalLowerFinite : Finite (fixedPoints k E.sigmaM) := E.finiteLower

include hLevi in
/-- Apply the precise ordinary source to the SAME original lower character
and constructed varying target. The comparison equality is a conclusion. -/
theorem ordinary_on_original_range
    (hBackground : AlgebraicFppfBackgroundR56.Statement)
    (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
    (P : PublishedSource (F := F0) (K := k)) (hSource : ConstructionInput P)
    {p : ℕ} [CharP k p] (hp : p.Prime) (C : PublishedCompactSupport k p)
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (hOrdinary : OrdinaryInput P C) (ell : CoefficientPrime p)
    (beta : Irr (j).range) (n : fixedPoints k F) :
    letI : Finite (fixedPoints k F) := E.finiteUpper
    let V := originalVarying D F hQuotient E i hF h hf r hpower hProduct cU hcU
    V.a n = n.val ∧ (∀ m : (j).range, V.b m = m.val.val) ∧
    FiniteBimoduleContractionR8.contract
      (eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData V).target ell
        (TrialityOriginalSkewSourceR50.comparisonData V).targetAction)
      (beta : (j).range → ℂ) n =
      (P.induction (originalModel D r F hpower hQuotient E)
        (VirtualFiberProduct.pullbackIrr
          (originalLowerEquiv D F hQuotient E i hF h hf).symm beta).closureValue n : ℂ) := by
  letI : Finite (fixedPoints k F) := E.finiteUpper
  refine ⟨originalVarying_upper D F hQuotient E i hF h hf r hpower hProduct cU hcU n,
    fun m => originalVarying_lower D F hQuotient E i hF h hf hLevi
      r hpower hProduct cU hcU m, ?_⟩
  exact varying_ordinary (F := F0) (K := k) D r F hpower hQuotient hProduct E cU hcU
    (MulEquiv.refl _) (originalLowerEquiv D F hQuotient E i hF h hf)
    hBackground hDescent hOrbit P hSource hp C hSupport hIso hOrdinary ell beta n

end Feit.ReeOriginalNormalizedOrdinaryR58
