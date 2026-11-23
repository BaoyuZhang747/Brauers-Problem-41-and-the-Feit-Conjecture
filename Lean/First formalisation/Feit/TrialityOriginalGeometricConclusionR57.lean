import Feit.TrialitySelectedThetaCoprimeR56
import Feit.TrialityOriginalGeometricSourceR57
import Feit.TrialityOriginalPacketCoprimeR56
import Feit.TrialityOriginalFiniteOrderProperR50

/-! The original nonisolated coprime conclusion for the prescribed chi.
Select its sign and theta once, retain one corrected-root geometric witness,
and apply the actual constructed Source to that same witness's data.
The original finite-order formulas imply properness through the same lower
coordinate map. Actual series, normalized Levi, image/quotient and ordinary/
radical cohomology inputs keep their precise published source scope.
The private chosen scheme in originalSource is retained by elaborating the
normal-comparison binder through that exact application. No Source premise,
old-choice equality or additional generic geometry wrapper is introduced. -/
noncomputable section
set_option Elab.async false
set_option stderrAsMessages false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalGeometricConclusionR57
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12 FiniteModelFixedActionR12
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open CyclicAutomorphismAmbient E6O7AlgebraicSeriesPairR45
open TrialityCoprimeOriginalPairSeedR45 TrialityOriginalFullRealizationR48
open TrialityCoprimeOriginalComplementR45 VirtualFiberProduct CharacterExtensions
open TrialitySelectedThetaCoprimeR56
open ClassicalCompactSupportInterfaceR8

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_GEOMETRIC_CONCLUSION_STAGE 00_AFTER_IMPORTS_AND_OPENS"
    (← IO.getStderr).flush

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

local instance rawFinite {S : Type} [Group S] [Fintype S]
    (psi : MulAut S) (E : Subgroup (Ambient psi ⧸ normal psi))
    (u : actualUpper (normal psi) E) :
    Finite ((actualNormal (normal psi) E) ⋊[action (normal psi) E u]
      (complement (normal psi) E u)) :=
  Finite.of_equiv ((actualNormal (normal psi) E) × complement (normal psi) E u)
    SemidirectProduct.equivProd.symm

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_GEOMETRIC_CONCLUSION_STAGE 10_BEFORE_PUBLIC_DECLARATION"
    (← IO.getStderr).flush

-- This component exclusion affects automated premise indexing only.
-- The public theorem and all explicit applications remain unchanged.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "original_selected_geometric_coprime"

/-- One selected theta and one original geometric witness give the full
character-stabilizer pair; finite properness is derived from the original orders. -/
theorem original_selected_geometric_coprime
(K k : Type) [Field K] [Fintype K] [Field k] [Algebra K k] [IsAlgClosed k]
  (G : Grp (Over (Spec (CommRingCat.of k)))) (sigma F : End G)
  (m : ℕ) (hroot : sigma^m=F)
  (hDomainG : FiniteModelSteinbergR11.Domain K k G sigma)
  [Fintype (fixedPoints k F)]

{X : Type} [MulAction (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) X]
  (D : LeviImages k G (X:=X)) (x : X)
  [Mono (D.inclusion x).hom.hom]
  (representative : Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) → End G)
  (himage : ∀ a y, (D.inclusion (a • y)).hom.hom.left.ker =
    (D.inclusion y ≫ representative a).hom.hom.left.ker)
  (FL : End (D.group x))
  [Finite (fixedPoints k FL)]
  (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
  (hDomainL : FiniteModelSteinbergR11.Domain K k (D.group x) FL)
  (hFL : FL ≫ D.inclusion x=D.inclusion x ≫ F)
  (hcomm : ∀ a, representative a ≫ F=F ≫ representative a)
  (hupper : ∀ a n, (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) a n).val=pointEnd k (representative a) n.val)


{TD : Type} [Group TD] (FD : TD →* TD)
  (series : TD → Set (Irr (fixedPoints k FL)))
  (dualOperator : MulAction.stabilizer (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) x → TD → TD)
  (hcov : ∀ a t chi, chi∈series t ↔
    Irr.automorphism (E6O7OriginalLowerActionR45.lowerAction
      k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper a)
      chi∈series (dualOperator a t))
  (hrational : ∀ z, FD z=z → ∀ t, series (z*t*z⁻¹)=series t)


(t : TD)


    (y0 : fixedPoints k F) (tauL : End (D.group x))
    (hrep : representative (⟨y0,generatorAut (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)⟩ : Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))=
      innerEnd k G y0.val*sigma)
    (hsquare : tauL ≫ D.inclusion x=D.inclusion x ≫ (innerEnd k G y0.val*sigma))
    (hTauDominant : IsDominant tauL.hom.hom.left)
    (hLeviReduced : IsReduced (D.group x).X.left)
    (z : TD) (hz : FD z=z)
    (hdual : ∀ ha : (⟨y0,generatorAut (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)⟩ : Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))∈MulAction.stabilizer (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) x,
      dualOperator ⟨⟨y0,generatorAut (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)⟩,ha⟩ t=z*t*z⁻¹)
    (hinner : ∀ b : fixedPoints k FL,
      representative (SemidirectProduct.inl ((fixedMap k (D.inclusion x) FL F hFL) b))=
        innerEnd k G (pointMap k (D.inclusion x) b.val))
    {W Q Qstar : Type} [Group W] [Group Q] [Group Qstar]
    (q : E6O8DualNormalizerR44.normalPair (Subgroup.zpowers (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)).subtype (pairStabilizer x (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper) (series t)) ⊤ →* Q)
    (hq : q.ker=((fixedMap k (D.inclusion x) FL F hFL)).range.comap
      (E6O8DualNormalizerR44.normalPair (Subgroup.zpowers (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)).subtype (pairStabilizer x (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper) (series t)) ⊤).subtype)
    (iDual : W →* TD) (Lstar : Subgroup W)
    (qstar : W →* Qstar) (hqstar : qstar.ker=Lstar)
    (quotientDual : Q →* Qstar) (hfaithful : Function.Injective quotientDual)
    (hcentral : (Subgroup.centralizer ({t} : Set TD)).comap iDual≤Lstar)
    (htransport : ∀ n : E6O8DualNormalizerR44.normalPair (Subgroup.zpowers (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)).subtype (pairStabilizer x (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper) (series t)) ⊤,
      ∃ d : W, quotientDual (q n)=qstar d ∧ ∃ l : Lstar,
        iDual d*t*(iDual d)⁻¹=iDual l.val*t*(iDual l.val)⁻¹)
    (hpartition : ∀ t u beta, beta∈series t → beta∈series u → series t=series u)
    (R : (fixedPoints k FL → cyclotomicClosure) →ₗ[cyclotomicClosure]
      (fixedPoints k F → cyclotomicClosure))
    (dualLevi : Subgroup TD) (semisimple : Set TD)
    (upperSeries : TD → Set (Irr (fixedPoints k F)))
    (hDL : ∀ s ∈ semisimple, FD s = s →
      Subgroup.centralizer ({s} : Set TD) ⊓ SkewFixedPoints.fixedSubgroup FD ≤ dualLevi →
      ∀ xi : Irr (fixedPoints k F), xi ∈ upperSeries s →
      ∃ signBool : Bool, ∃! beta : Irr (fixedPoints k FL), beta ∈ series s ∧
        ∀ n, xi n = ((-1 : cyclotomicClosure)^signBool.toNat * R beta.closureValue n : ℂ))
    (hGalois : ∀ s ∈ semisimple, FD s = s →
      ∀ beta : Irr (fixedPoints k FL), beta ∈ series s →
      ∀ (gamma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) n,
        R (fun y => gamma (beta.closureValue y)) n = gamma (R beta.closureValue n))
    (ht : t ∈ semisimple) (hFt : FD t = t)
    (connected : Subgroup TD)
    (hconnected : Subgroup.centralizer ({t} : Set TD) = connected)
    (hLevi : connected ≤ dualLevi)
    (chi : Irr (fixedPoints k F)) (hmember : chi ∈ upperSeries t)
    (hR : ∀ (a : MulAction.stabilizer (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) x) beta,
      beta∈series t → ∀ n,
      R (Irr.automorphism ((E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper) a) beta).closureValue n=
        R beta.closureValue ((originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) a.val).symm n))
    (phi : MulAut (fixedPoints k F)) (period : ℕ)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi period)
    (hsub : Subgroup.zpowers (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)=Subgroup.zpowers (phi^selectedPower phi chi))
    (haorder : orderOf (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)=m)
    {p : ℕ} [CharP k p]
    (qSize rootCount : ℕ) (hqSize : 1 < qSize)
    (hrootCount : rootCount=0 ∨ rootCount=1 ∨ rootCount=3)
    (hS : TrialityOriginalFiniteOrderProperR50.primePart p
      (Nat.card (fixedPoints k F))=qSize^12)
    (hL : TrialityOriginalFiniteOrderProperR50.primePart p
      (Nat.card (fixedPoints k FL))=qSize^rootCount) :
    let choice := selected k F FL FD dualLevi semisimple upperSeries series R hDL hGalois t ht hFt connected hconnected hLevi chi hmember
    let H := (((SelectorStabilizerGeometryR2.automorphisms choice.val.2).comap (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper)).map (MulAction.stabilizer (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) x).subtype)
    let d := TrialityOriginalGeometricPacketR57.original_geometric_data K k G sigma F m hroot hDomainG D x representative himage FL hLang hDomainL hFL hcomm hupper
      FD series dualOperator hcov hrational t y0 tauL hrep hsquare hTauDominant hLeviReduced z hz hdual
      hinner q hq iDual Lstar qstar hqstar quotientDual hfaithful hcentral htransport
      hpartition R chi choice.val.2 choice.val.1.toNat choice.property.1 choice.property.2.1
      choice.property.2.2.2 hR phi period recognition hsub H rfl haorder
    let a0 := FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG
    let E : Subgroup (Ambient a0 ⧸ normal a0) := ⊤
    let am := action (normal a0) E d.data.upper
    let bm := TrialityCoprimeOriginalLowerR47.lowerAction
      (normal a0) H E d.data.upper d.data.upper_mem
    let hbm := TrialityCoprimeOriginalLowerR47.lowerAction_val
      (normal a0) H E d.data.upper d.data.upper_mem
    let Nm := EvenDOriginalAmbientFibreR44.normal am
    let Hm := EvenDOriginalAmbientFibreR44.lower am
      (actualTorus (normal a0) H E) bm hbm
    ∀ (U : Grp (Over (Spec (CommRingCat.of k)))) (iU : U ⟶ G)
    (hLeviNormalizes : ∀ l : base k ⟶ (D.group x).X,
      ∃ c : Aut U, HomogeneousQuotientTranslationsR8.Normalizes k
        (i:=iU) (pointMap k (D.inclusion x) l) c.hom)
    (hiU : IsClosedImmersion iU.hom.hom.left)
    (hGft : LocallyOfFiniteType G.X.hom) (hGqc : QuasiCompact G.X.hom)
    (hGaff : IsAffine G.X.left)
    (hPred : IsReduced (CyclicEndomorphismFixedR8.product G (m-1+1)).X.left)
    (V : Grp (Over (Spec (CommRingCat.of k))))
    (j : V ⟶ CyclicEndomorphismFixedR8.product G (m-1+1))
    (hj : IsClosedImmersion j.hom.hom.left)
    (qImage : CyclicEndomorphismFixedR8.product U (m-1+1) ⟶ V)
    (hImageSquare : qImage ≫ j=
      SkewEndomorphismNaturalityR8.productMap iU (m-1+1) ≫
        SkewGroupSchemeFixedR8.skewEnd G (1 : Aut G)
          (TrialityOriginalGeometricActionR57.correctedEnd (hroot:=hroot) d) (m-1+1))
    (hImageInjective : Function.Injective qImage.hom.hom.left.appTop)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
    (C : PublishedCompactSupport k p) (ell : CoefficientPrime p)
    (hp : p.Prime) (hInt : IntegerTraceInput C)
    (skew : TrialityOriginalSkewSourceR50.SkewData k Nm (Nm.subgroupOf Hm))
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (hOrdinary : ∀ beta ∈ TrialityOriginalCoprimeSourceR50.coprimeSeries
      a0 H E d.data.upper d.data.upper_mem d.data.lower (series t),
      FiniteBimoduleContractionR8.contract
        (eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData skew).target ell
          (TrialityOriginalSkewSourceR50.comparisonData skew).targetAction)
        (beta : _ → ℂ)=TrialityOriginalCoprimeSourceR50.ordinary
          a0 H E d.data.upper d.data.upper_mem d.data.lower R beta)
    (hRadical : _)
    (hBrauer : ∀ (J : Type) [Group J] [Finite J], BrauerRealisationInput J),
    let source := TrialityOriginalGeometricSourceR57.originalSource (hroot:=hroot)
      d iU hsquare hLeviNormalizes hiU hGft hGqc hGaff hPred V j hj qImage
      hImageSquare hImageInjective hQuotient hOrbit phi chi hsub (series t)
      choice.property.1 R choice.val.1.toNat choice.property.2.1
      (hGalois t ht hFt choice.val.2 choice.property.1)
      C ell hp hInt skew hSupport hIso hOrdinary hRadical hBrauer
    ∃ (b : Bool) (theta : Irr (fixedPoints k FL))
      (P : CyclotomicMatchedPairRealization (fixedPoints k F) chi.realization
        (characterStabilizer chi)),
      b=choice.val.1 ∧ theta=choice.val.2 ∧ theta∈series t ∧
      (∀ n, chi n=((-1 : cyclotomicClosure)^b.toNat*R theta.closureValue n : ℂ)) ∧
      chi.field≤theta.field ∧ P.pair.alpha.field=theta.field := by
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GEOMETRIC_CONCLUSION_STAGE 20_TACTIC_ENTRY"
      (← IO.getStderr).flush
  intro choice H d a0 E am bm hbm Nm Hm U iU hLeviNormalizes hiU hGft hGqc
    hGaff hPred V j hj qImage hImageSquare hImageInjective hQuotient hOrbit
    C ell hp hInt skew hSupport hIso hOrdinary hRadical hBrauer source
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GEOMETRIC_CONCLUSION_STAGE 30_AFTER_INTRO"
      (← IO.getStderr).flush
  have hcount : rootCount<12 := by
    rcases hrootCount with h | h | h <;> subst rootCount <;> decide
  have hcard : Nat.card (fixedPoints k FL)≠Nat.card (fixedPoints k F) :=
    TrialityOriginalFiniteOrderProperR50.original_finite_orders_ne
      p qSize rootCount hqSize hcount hS hL
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GEOMETRIC_CONCLUSION_STAGE 40_AFTER_FINITE_ORDER"
      (← IO.getStderr).flush
  have hproper : normal a0 ⊓ H<normal a0 :=
    TrialityOriginalFiniteOrderProperR50.proper_of_original_coordinates a0 H
      (fixedMap k (D.inclusion x) FL F hFL)
      (fixedMap_injective k (D.inclusion x) FL F hFL)
      d.data.lower d.data.lower_val hcard
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GEOMETRIC_CONCLUSION_STAGE 50_AFTER_PROPERNESS"
      (← IO.getStderr).flush
  obtain ⟨P,hfield⟩ :=
    TrialityOriginalPacketCoprimeR56.original_packet_full_stabilizer
      phi period recognition chi a0 hsub H choice.val.2
      (fixedMap k (D.inclusion x) FL F hFL) m d.data (k:=k) (p:=p) source hproper
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GEOMETRIC_CONCLUSION_STAGE 60_AFTER_PACKET_OBTAIN"
      (← IO.getStderr).flush
  exact ⟨choice.val.1,choice.val.2,P,rfl,rfl,choice.property.1,
    choice.property.2.1,choice.property.2.2.1,hfield⟩

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_GEOMETRIC_CONCLUSION_STAGE 70_AFTER_PUBLIC_DECLARATION"
    (← IO.getStderr).flush

end Feit.TrialityOriginalGeometricConclusionR57
