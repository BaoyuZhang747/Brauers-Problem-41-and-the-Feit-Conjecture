import Feit.EvenDOriginalBDRNormalTraceR57
import Feit.OriginalBDRDesignatedSourceR57

/-! The two SAME raw loci in the designated original BDR comparison.
Both normal actions and their identifications with the prescribed Y actions
come from the same-Q construction. The second trace is transported by the
actual common ambient/Levi fixed-point maps. The literal rational series and
actual dimensions determine the contraction and sign. No trace equality or
isomorphism is an extra premise. The published designated clause, its precise
original root/Frobenius/dual interpretation and registration remain explicit;
this file does not assert an inhabitant or populate the original model. -/
noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Feit.EvenDOriginalBDRContractionR57
open GeneralReductiveDLSourceR57 OriginalBDRActualTorusDataR57
open OriginalBDRDesignatedSourceR57 EvenDOriginalBDRNormalTraceR57
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open GroupSchemeFixedPointActionR8 HomogeneousLangFiberR8
open HomogeneousQuotientTranslationsR8 ClassicalCompactSupportInterfaceR8
open EvenDNormalSeriesProjectionR57 FiniteBimoduleContractionR8

local instance overFiniteLimits (K : Type) [Field K] :
    HasFiniteLimits (Over (Spec (CommRingCat.of K))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (K : Type) [Field K] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of K)))) where
  out _ := inferInstance

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
  [IsAlgClosed K] [Algebra.IsAlgebraic F K]
  (D₀ D₁ D₀star D₁star : Model F K)
  (Q₀ : QuotientData K D₀.G D₀.U (D₀.iU ≫ D₀.iP))
  (R₀ : QuotientData K D₀.G D₀.J D₀.j)
  (P₀ : QuotientData K D₀.G (pullback (D₀.iU ≫ D₀.iP) D₀.j)
    (pullback.fst (D₀.iU ≫ D₀.iP) D₀.j ≫ (D₀.iU ≫ D₀.iP)))
  (Q₁ : QuotientData K D₁.G D₁.U (D₁.iU ≫ D₁.iP))
  (R₁ : QuotientData K D₁.G D₁.J D₁.j)
  (P₁ : QuotientData K D₁.G (pullback (D₁.iU ≫ D₁.iP) D₁.j)
    (pullback.fst (D₁.iU ≫ D₁.iP) D₁.j ≫ (D₁.iU ≫ D₁.iP)))
  (cU₀ : fixedPoints K D₀.sigmaM → Aut D₀.U)
  (cJ₀ : fixedPoints K D₀.sigmaM → Aut D₀.J)
  (hcU₀ : ∀ m, Normalizes K (i := D₀.iU ≫ D₀.iP) (lowerPoint D₀ m) (cU₀ m).hom)
  (hcJ₀ : ∀ m, Normalizes K (i := D₀.j) (lowerPoint D₀ m) (cJ₀ m).hom)
  (cU₁ : fixedPoints K D₁.sigmaM → Aut D₁.U)
  (cJ₁ : fixedPoints K D₁.sigmaM → Aut D₁.J)
  (hcU₁ : ∀ m, Normalizes K (i := D₁.iU ≫ D₁.iP) (lowerPoint D₁ m) (cU₁ m).hom)
  (hcJ₁ : ∀ m, Normalizes K (i := D₁.j) (lowerPoint D₁ m) (cJ₁ m).hom)

local notation "O₀" => HomogeneousQuotientIntersectionMapR8.orbit K
  (D₀.iU ≫ D₀.iP) D₀.j Q₀ R₀ P₀
local notation "O₁" => HomogeneousQuotientIntersectionMapR8.orbit K
  (D₁.iU ≫ D₁.iP) D₁.j Q₁ R₁ P₁
local notation "X₀" => locus K Q₀ R₀ D₀.sigma D₀.step D₀.imageFactorization.symm O₀
local notation "X₁" => locus K Q₁ R₁ D₁.sigma D₁.step D₁.imageFactorization.symm O₁

variable (hft₀ : LocallyOfFiniteType (X₀).hom) (hqc₀ : QuasiCompact (X₀).hom)
  (hd₀ : IsClosedImmersion (pullback.diagonal (X₀).hom))
  (hft₁ : LocallyOfFiniteType (X₁).hom) (hqc₁ : QuasiCompact (X₁).hom)
  (hd₁ : IsClosedImmersion (pullback.diagonal (X₁).hom))

include hft₀ hqc₀ hd₀ hft₁ hqc₁ hd₁

/-- The prescribed beta contraction on the SAME two raw product loci.
The finite right-series calculation uses inverse beta values and no degree
factor or inverse-stability assumption. -/
theorem raw_normal_contraction
    (hBackground : AlgebraicFppfBackgroundR56.Statement)
    (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement K)
    (S : PublishedSource (F := F) (K := K)) (hSource : ConstructionInput S)
    {p : ℕ} [CharP K p] (hp : p.Prime) (C : PublishedCompactSupport K p)
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (hOrdinary : OrdinaryInput S C)
    [IsCommMonObj (Gm K).X] (c : UnitCoordinates K)
    (j : RootsOfUnityIdentification K p)
    (T₀ T₀star : Grp (Over (Spec (CommRingCat.of K))))
    [IsCommMonObj T₀.X] [IsCommMonObj T₀star.X]
    (i₀ : T₀ ⟶ D₀.M) (i₀star : T₀star ⟶ D₀star.M)
    (I J : Type) [Finite I] [Finite J]
    (D : CommonDualDictionary D₀ D₁ D₀star D₁star c T₀ T₀star i₀ i₀star I J p)
    (s : fixedPoints K D₀star.sigmaM)
    (hsemisimple : PrimeToPSemisimple p s)
    (hcentralizer : FullCentralizerInLevi D₀star s)
    (hBDR : NormalComparisonInput S C c j D₀ D₁ D₀star D₁star
      T₀ T₀star i₀ i₀star I J D s Q₀ Q₁)
    (ell : CoefficientPrime p) (d₀ d₁ : ℕ)
    (hdim₀ : topologicalKrullDim (S.variety D₀ Q₀).obj.left = (d₀ : WithBot ℕ∞))
    (hdim₁ : topologicalKrullDim (S.variety D₁ Q₁).obj.left = (d₁ : WithBot ℕ∞))
    (beta : Irr (fixedPoints K D₀.sigmaM))
    (hbeta : rationalSeries S c p j D.roots.delta D.tori s beta) :
    contract
      (eulerTrace C (modelGeometry D₀ Q₀ R₀ P₀ hft₀ hqc₀ hd₀) ell
        (modelAction D₀ Q₀ R₀ P₀ cU₀ cJ₀ hcU₀ hcJ₀)) (beta : _ → ℂ) =
      fun n => (-1 : ℂ)^(d₀+d₁) * contract
        (fun x => eulerTrace C (modelGeometry D₁ Q₁ R₁ P₁ hft₁ hqc₁ hd₁) ell
          (modelAction D₁ Q₁ R₁ P₁ cU₁ cJ₁ hcU₁ hcJ₁)
          (D.primal.upperFixed.symm x.1, D.primal.lowerFixed.symm x.2))
        (beta : _ → ℂ) n := by
  classical
  have h₀ := model_normal_trace D₀ Q₀ R₀ P₀ cU₀ cJ₀ hcU₀ hcJ₀
    hBackground hDescent hOrbit S hSource hft₀ hqc₀ hd₀ hp C hSupport hIso ell
  have h₁ := model_normal_trace D₁ Q₁ R₁ P₁ cU₁ cJ₁ hcU₁ hcJ₁
    hBackground hDescent hOrbit S hSource hft₁ hqc₁ hd₁ hp C hSupport hIso ell
  let E := seriesFinset S c p j D₀ D₁ D₀star D₁star T₀ T₀star i₀ i₀star I J D s
  have hmem : beta ∈ E := by
    letI : Fintype (Irr (fixedPoints K D₀.sigmaM)) := Fintype.ofFinite _
    letI : DecidablePred (rationalSeries S c p j D.roots.delta D.tori s) :=
      fun b => Classical.propDecidable (rationalSeries S c p j D.roots.delta D.tori s b)
    dsimp only [E, seriesFinset]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ beta, hbeta⟩
  have hprojected := hBDR inferInstance inferInstance hp inferInstance
    hSource hOrdinary hsemisimple hcentralizer ell d₀ d₁ hdim₀ hdim₁
  have hsecond :
      (fun x => eulerTrace C (modelGeometry D₁ Q₁ R₁ P₁ hft₁ hqc₁ hd₁) ell
        (modelAction D₁ Q₁ R₁ P₁ cU₁ cJ₁ hcU₁ hcJ₁)
        (D.primal.upperFixed.symm x.1, D.primal.lowerFixed.symm x.2)) =
      secondNormalTrace S C D₀ D₁ D.primal Q₁ ell := by
    funext x
    exact congrFun h₁ (D.primal.upperFixed.symm x.1, D.primal.lowerFixed.symm x.2)
  rw [h₀,hsecond]
  exact contraction_of_projected_equality E
    (eulerTrace C (S.variety D₀ Q₀) ell (S.action D₀ Q₀))
    (secondNormalTrace S C D₀ D₁ D.primal Q₁ ell)
    ((-1 : ℂ)^(d₀+d₁)) hprojected beta hmem

end Feit.EvenDOriginalBDRContractionR57
