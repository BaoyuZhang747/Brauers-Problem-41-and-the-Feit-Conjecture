import Feit.TrialityOriginalCoprimeOpaqueSourceR51
import Feit.TrialityOriginalFiniteOrderProperR50

/-! The no-primary original caller constructs its SAME coprime finite-Levi
source on the actual corrected bare-root word. The root need only generate
the selected cyclic actor; no equality with its canonical generator is used.
Once that root fixes chi, its own stabilizer step is one, so the already
checked source factory applies without copying its cohomology proof.
The retained original data and finite-order theorem supply all lower
coordinates, corrected word, period, cover and finite properness. Primitive
scheme/skew maps and universal normal-only series operators remain exact
original source obligations, with stable and varying varieties distinct. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalCyclicGeometryMatchedR50
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12 FiniteModelFixedActionR12
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open CyclicAutomorphismAmbient E6O7AlgebraicSeriesPairR45
open TrialityCoprimeOriginalPairSeedR45 TrialityOriginalFullRealizationR48
open TrialityCoprimeOriginalComplementR45 VirtualFiberProduct CharacterExtensions
open TrialityOriginalCyclicDataR49 TrialityOriginalFiniteOrderProperR50

local instance rawFinite {S : Type} [Group S] [Fintype S]
    (psi : MulAut S) (E : Subgroup (Ambient psi ⧸ normal psi))
    (u : actualUpper (normal psi) E) :
    Finite ((actualNormal (normal psi) E) ⋊[action (normal psi) E u]
      (complement (normal psi) E u)) :=
  Finite.of_equiv ((actualNormal (normal psi) E) × complement (normal psi) E u)
    SemidirectProduct.equivProd.symm

/-- The actual fixing root has step one relative to its own cyclic group. -/
theorem original_fixed_step_one {S : Type} [Group S] [Fintype S]
    (phi psi : MulAut S) (chi : Irr S)
    (hsub : Subgroup.zpowers psi=Subgroup.zpowers (phi^selectedPower phi chi)) :
    selectedPower psi chi=1 := by
  letI : Finite (MulAut S) :=
    Finite.of_injective (fun f : MulAut S => (f : S → S)) DFunLike.coe_injective
  have hfix := TrialityOriginalCyclicActorR49.generator_fixed phi chi psi hsub
  have hle : Subgroup.zpowers psi ≤ SelectorStabilizerGeometryR2.automorphisms chi :=
    Subgroup.zpowers_le.mpr hfix
  have hstab : CyclicCharacterStabilizerR12.stabilizer psi chi=⊤ := by
    apply top_unique
    intro g _
    exact hle g.property
  have hcard : Nat.card (CyclicCharacterStabilizerR12.stabilizer psi chi)=orderOf psi := by
    rw [hstab]
    exact (Nat.card_congr (Subgroup.topEquiv :
      (⊤ : Subgroup (Subgroup.zpowers psi)) ≃* Subgroup.zpowers psi).toEquiv).trans
      (Nat.card_zpowers psi)
  change orderOf psi / Nat.card (CyclicCharacterStabilizerR12.stabilizer psi chi)=1
  rw [hcard]
  exact Nat.div_self (orderOf_pos psi)

theorem original_coprime_from_original_geometry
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
    (chi : Irr (fixedPoints k F)) (theta : Irr (fixedPoints k FL)) (sign : ℕ)
    (htheta : theta∈series t)
    (heq : ∀ n, chi n=((-1 : cyclotomicClosure)^sign*R theta.closureValue n : ℂ))
    (hGalois : ∀ (gamma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (n : fixedPoints k F),
      R (fun l => gamma (theta.closureValue l)) n=gamma (R theta.closureValue n))
    (hunique : ∀ beta : Irr (fixedPoints k FL), beta∈series t →
      (∀ n, chi n=((-1 : cyclotomicClosure)^sign*R beta.closureValue n : ℂ)) → beta=theta)
    (hR : ∀ (a : MulAction.stabilizer (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) x) beta,
      beta∈series t → ∀ n,
      R (Irr.automorphism ((E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper) a) beta).closureValue n=
        R beta.closureValue ((originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) a.val).symm n))
    (phi : MulAut (fixedPoints k F)) (period : ℕ)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi period)
    (hsub : Subgroup.zpowers (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)=Subgroup.zpowers (phi^selectedPower phi chi))
    (H : Subgroup (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))) (hH : H=(((SelectorStabilizerGeometryR2.automorphisms theta).comap (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper)).map (MulAction.stabilizer (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) x).subtype))
    (haorder : orderOf (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)=m)
    {p : ℕ} [CharP k p]
    (qSize rootCount : ℕ) (hqSize : 1 < qSize)
    (hrootCount : rootCount=0 ∨ rootCount=1 ∨ rootCount=3)
    (hS : primePart p (Nat.card (fixedPoints k F))=qSize^12)
    (hL : primePart p (Nat.card (fixedPoints k FL))=qSize^rootCount) :
    let a0 := FiniteModelFixedActionR12.fixedAut k G K sigma F
      (commute_of_power k G sigma F m hroot) hDomainG
    let data := original_data K k G sigma F m hroot hDomainG D x representative himage FL hLang hDomainL hFL hcomm hupper
      FD series dualOperator hcov hrational t y0 tauL hrep hsquare hTauDominant hLeviReduced z hz hdual
      hinner q hq iDual Lstar qstar hqstar quotientDual hfaithful hcentral htransport
      hpartition R chi theta sign htheta heq hunique hR phi period recognition hsub H hH haorder
    let E : Subgroup (Ambient a0 ⧸ normal a0) := ⊤
    let am := action (normal a0) E data.upper
    let bm := TrialityCoprimeOriginalLowerR47.lowerAction
      (normal a0) H E data.upper data.upper_mem
    let hbm := TrialityCoprimeOriginalLowerR47.lowerAction_val
      (normal a0) H E data.upper data.upper_mem
    let Nm := EvenDOriginalAmbientFibreR44.normal am
    let Hm := EvenDOriginalAmbientFibreR44.lower am
      (actualTorus (normal a0) H E) bm hbm
    ∀ (Gm : TrialityOriginalPrimarySchemeSourceR50.SchemeData k Nm Hm)
    (C : ClassicalCompactSupportInterfaceR8.PublishedCompactSupport k p)
    (ell : ClassicalCompactSupportInterfaceR8.CoefficientPrime p)
    (hp : p.Prime) (hInt : ClassicalCompactSupportInterfaceR8.IntegerTraceInput C)
    (skew : TrialityOriginalSkewSourceR50.SkewData k Nm (Nm.subgroupOf Hm))
    (hSupport : ClassicalCompactSupportInterfaceR8.SupportInput C)
    (hIso : ClassicalCompactSupportInterfaceR8.IsomorphismTransportInput C)
    (hOrdinary : ∀ beta ∈ TrialityOriginalCoprimeSourceR50.coprimeSeries
      a0 H E data.upper data.upper_mem data.lower (series t),
      FiniteBimoduleContractionR8.contract
        (ClassicalCompactSupportInterfaceR8.eulerTrace C
          (TrialityOriginalSkewSourceR50.comparisonData skew).target ell
          (TrialityOriginalSkewSourceR50.comparisonData skew).targetAction)
        (beta : _ → ℂ)=TrialityOriginalCoprimeSourceR50.ordinary
          a0 H E data.upper data.upper_mem data.lower R beta)
    (hRadical : ∀ beta ∈ TrialityOriginalCoprimeSourceR50.coprimeSeries
      a0 H E data.upper data.upper_mem data.lower (series t), ∃ shift : ℕ,
      FiniteBimoduleContractionR8.contract
        (ClassicalCompactSupportInterfaceR8.eulerTrace C
          (TrialityOriginalPrimarySchemeSourceR50.geometry Nm Hm Gm) ell
          (TrialityOriginalNormalDLR50.originalTranslation Nm Hm Gm))
        (beta : _ → ℂ)=fun n => (-1 : ℂ)^shift * FiniteBimoduleContractionR8.contract
          (ClassicalCompactSupportInterfaceR8.eulerTrace C
            (TrialityOriginalSkewSourceR50.comparisonData skew).source ell
            (TrialityOriginalSkewSourceR50.comparisonData skew).sourceAction)
          (beta : _ → ℂ) n)
    (hBrauer : ∀ (J : Type) [Group J] [Finite J], BrauerRealisationInput J),
    ∃ Q : CyclotomicMatchedPairRealization (fixedPoints k F) chi.realization (characterStabilizer chi),
      Q.pair.alpha.field=theta.field := by
  intro a0 data E am bm hbm Nm Hm Gm C ell hp hInt skew hSupport hIso hOrdinary hRadical hBrauer
  have ha0 : a0=a0^selectedPower a0 chi := by
    rw [original_fixed_step_one phi a0 chi hsub,pow_one]
  let Dm := TrialityOriginalCoprimeOpaqueSourceR51.originalSource
    a0 H E data.upper data.upper_mem data.lower a0 chi ha0 theta (series t) htheta
    R sign heq hGalois data.lower_invariant Gm C ell hp hInt skew hSupport hIso
    hOrdinary hRadical hBrauer
  exact TrialityOriginalFiniteOrderProperR50.original_coprime_from_finite_orders
    K k G sigma F m hroot hDomainG D x representative himage FL hLang hDomainL hFL hcomm hupper
      FD series dualOperator hcov hrational t y0 tauL hrep hsquare hTauDominant hLeviReduced z hz hdual
      hinner q hq iDual Lstar qstar hqstar quotientDual hfaithful hcentral htransport
      hpartition R chi theta sign htheta heq hunique hR phi period recognition hsub H hH haorder Dm qSize rootCount hqSize hrootCount hS hL

-- Exact export checks without expanding the large dependent caller type.
-- The first serialized type/value and axiom audit remains separate.
run_cmd do
  for declaration in #[
      `Feit.TrialityOriginalCyclicGeometryMatchedR50.original_fixed_step_one,
      `Feit.TrialityOriginalCyclicGeometryMatchedR50.original_coprime_from_original_geometry] do
    let .thmInfo _ ← Lean.getConstInfo declaration
      | throwError "Missing original cyclic geometry theorem export"
    Lean.logInfo m!"FEIT_EXPORT_EXISTS {declaration}"
end Feit.TrialityOriginalCyclicGeometryMatchedR50
