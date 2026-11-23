import Feit.TrialityNontoralOriginalInvariantMatchedR50
import Feit.TrialityOriginalFiniteOrderProperR50

/-! Original T3 on the literal algebraic-Levi/theta normalizer. The retained
original pair constructor supplies the SAME lower equivalence, supplement
and lower invariance internally. The original fixed-map coordinates and
precise same-model finite order formulas supply finite properness. The
actual invariant raw-skew endpoint returns the original S/full stabilizer
and the literal original theta.field. Coprime source Dm is indexed by that
constructed lower character; its field bound is reused, not proved anew.
No independently supplied lower equivalence, supplement, invariance or
properness outcome is input. Exact geometry/series/order applications and
the normalized coprime root attachment remain explicit obligations. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityNontoralOriginalNormalizerMatchedR50
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open CyclicAutomorphismAmbient E6O7AlgebraicSeriesPairR45
open TrialityCoprimeOriginalPairSeedR45 TrialityOriginalFullRealizationR48
open TrialityCoprimeOriginalComplementR45 VirtualFiberProduct CharacterExtensions

theorem original_nontoral_from_normalizer_and_orders
(k : Type) [Field k]
  (G : Grp (Over (Spec (CommRingCat.of k)))) (F : End G)
  [Fintype (fixedPoints k F)] (psi : MulAut (fixedPoints k F))

{X : Type} [MulAction (Ambient psi) X]
  (D : LeviImages k G (X:=X)) (x : X)
  [Mono (D.inclusion x).hom.hom]
  (representative : Ambient psi → End G)
  (himage : ∀ a y, (D.inclusion (a • y)).hom.hom.left.ker =
    (D.inclusion y ≫ representative a).hom.hom.left.ker)
  (FL : End (D.group x))
  [Finite (fixedPoints k FL)]
  (hFL : FL ≫ D.inclusion x=D.inclusion x ≫ F)
  (hcomm : ∀ a, representative a ≫ F=F ≫ representative a)
  (hupper : ∀ a n, (originalUpper k G F psi a n).val=pointEnd k (representative a) n.val)


{TD : Type} [Group TD] (FD : TD →* TD)
  (series : TD → Set (Irr (fixedPoints k FL)))
  (dualOperator : MulAction.stabilizer (Ambient psi) x → TD → TD)
  (hcov : ∀ a t chi, chi∈series t ↔
    Irr.automorphism (E6O7OriginalLowerActionR45.lowerAction
      k G D x representative himage F FL hFL hcomm (originalUpper k G F psi) hupper a)
      chi∈series (dualOperator a t))
  (hrational : ∀ z, FD z=z → ∀ t, series (z*t*z⁻¹)=series t)


(t : TD)


    (y0 : fixedPoints k F) (sigma : End G) (tauL : End (D.group x))
    (hrep : representative (⟨y0,generatorAut psi⟩ : Ambient psi)=
      innerEnd k G y0.val*sigma)
    (hsquare : tauL ≫ D.inclusion x=D.inclusion x ≫ (innerEnd k G y0.val*sigma))
    (hTauDominant : IsDominant tauL.hom.hom.left)
    (hLeviReduced : IsReduced (D.group x).X.left)
    (z : TD) (hz : FD z=z)
    (hdual : ∀ ha : (⟨y0,generatorAut psi⟩ : Ambient psi)∈MulAction.stabilizer (Ambient psi) x,
      dualOperator ⟨⟨y0,generatorAut psi⟩,ha⟩ t=z*t*z⁻¹)
    (hinner : ∀ b : fixedPoints k FL,
      representative (SemidirectProduct.inl ((fixedMap k (D.inclusion x) FL F hFL) b))=
        innerEnd k G (pointMap k (D.inclusion x) b.val))
    {W Q Qstar : Type} [Group W] [Group Q] [Group Qstar]
    (q : E6O8DualNormalizerR44.normalPair (Subgroup.zpowers psi).subtype (pairStabilizer x (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F psi) hupper) (series t)) ⊤ →* Q)
    (hq : q.ker=((fixedMap k (D.inclusion x) FL F hFL)).range.comap
      (E6O8DualNormalizerR44.normalPair (Subgroup.zpowers psi).subtype (pairStabilizer x (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F psi) hupper) (series t)) ⊤).subtype)
    (iDual : W →* TD) (Lstar : Subgroup W)
    (qstar : W →* Qstar) (hqstar : qstar.ker=Lstar)
    (quotientDual : Q →* Qstar) (hfaithful : Function.Injective quotientDual)
    (hcentral : (Subgroup.centralizer ({t} : Set TD)).comap iDual≤Lstar)
    (htransport : ∀ n : E6O8DualNormalizerR44.normalPair (Subgroup.zpowers psi).subtype (pairStabilizer x (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F psi) hupper) (series t)) ⊤,
      ∃ d : W, quotientDual (q n)=qstar d ∧ ∃ l : Lstar,
        iDual d*t*(iDual d)⁻¹=iDual l.val*t*(iDual l.val)⁻¹)
    (hpartition : ∀ t u beta, beta∈series t → beta∈series u → series t=series u)
    (R : (fixedPoints k FL → cyclotomicClosure) →ₗ[cyclotomicClosure]
      (fixedPoints k F → cyclotomicClosure))
    (chi : Irr (fixedPoints k F)) (theta : Irr (fixedPoints k FL)) (sign : ℕ)
    (htheta : theta∈series t)
    (heq : ∀ n, chi n=((-1 : cyclotomicClosure)^sign*R theta.closureValue n : ℂ))
    (hunique : ∀ beta : Irr (fixedPoints k FL), beta∈series t →
      (∀ n, chi n=((-1 : cyclotomicClosure)^sign*R beta.closureValue n : ℂ)) → beta=theta)
    (hR : ∀ (a : MulAction.stabilizer (Ambient psi) x) beta,
      beta∈series t → ∀ n,
      R (Irr.automorphism ((E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F psi) hupper) a) beta).closureValue n=
        R beta.closureValue ((originalUpper k G F psi a.val).symm n))
    (H : Subgroup (Ambient psi)) (hH : H=(((SelectorStabilizerGeometryR2.automorphisms theta).comap (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F psi) hupper)).map (MulAction.stabilizer (Ambient psi) x).subtype))
    (phi : MulAut (fixedPoints k F)) (f : ℕ)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi f)
    (hpsi : psi=phi ^ selectedPower phi chi)
    [IsAlgClosed k] {p : ℕ} [CharP k p]
    (qSize rootCount : ℕ) (hqSize : 1 < qSize) (hcount : rootCount < 12)
    (hSOrder : TrialityOriginalFiniteOrderProperR50.primePart p
      (Nat.card (fixedPoints k F))=qSize^12)
    (hLOrder : TrialityOriginalFiniteOrderProperR50.primePart p
      (Nat.card (fixedPoints k FL))=qSize^rootCount) :
    let lowerData := TrialityOriginalCyclicDataR49.original_theta_lower_data
      k G F psi D x representative himage FL hFL hcomm hupper FD series dualOperator
      hcov hrational t y0 sigma tauL hrep hsquare hTauDominant hLeviReduced z hz hdual
      hinner q hq iDual Lstar qstar hqstar quotientDual hfaithful hcentral htransport
      hpartition R chi theta sign htheta heq hunique hR
      (TrialityOriginalCyclicActorR49.generator_fixed phi chi psi (by rw [hpsi])) H hH
    let theta0 := pullbackIrr lowerData.lower theta
    ∀ (Em E3 : Subgroup ((CyclicAutomorphismAmbient.Ambient psi) ⧸ (CyclicAutomorphismAmbient.normal psi)))
    (u : actualUpper (CyclicAutomorphismAmbient.normal psi) Em) (huH : (u : (CyclicAutomorphismAmbient.Ambient psi))∈H)
    (m : ℕ) (hperiod : u^m=1) (horder : orderOf (preimageMap (CyclicAutomorphismAmbient.normal psi) Em u)=m)
    (hgen : Subgroup.zpowers (preimageMap (CyclicAutomorphismAmbient.normal psi) Em u)=⊤)
    (Dm : TrialityFiniteLeviOriginalLocalR48.Source
      («N» := (CyclicAutomorphismAmbient.normal psi)) (H := H) (E := Em) (u := u) (huH := huH)
      (k := k) (p := p) (chi := (originalCharacter psi chi)) (theta := theta0))
    (G3 : TrialityOriginalPrimarySchemeSourceR50.SchemeData k (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) (actualLower (CyclicAutomorphismAmbient.normal psi) H E3))
    (C : ClassicalCompactSupportInterfaceR8.PublishedCompactSupport k p)
    (ell : ClassicalCompactSupportInterfaceR8.CoefficientPrime p)
    (normalSign : ℕ) (hp : p.Prime)
    (hInt : ClassicalCompactSupportInterfaceR8.IntegerTraceInput C)
    (skew : TrialityOriginalSkewSourceR50.SkewData k (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) (Subgroup.subgroupOf (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) (actualLower (CyclicAutomorphismAmbient.normal psi) H E3)))
    (hSupport : ClassicalCompactSupportInterfaceR8.SupportInput C)
    (hIso : ClassicalCompactSupportInterfaceR8.IsomorphismTransportInput C)
    (primarySeries : Set (Irr (Subgroup.subgroupOf (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) (actualLower (CyclicAutomorphismAmbient.normal psi) H E3)))) (hthetaSeries : (VirtualFiberProduct.pullbackIrr (TrialityPrimaryFiniteLeviLocalR48.lowerNormalOriginal (CyclicAutomorphismAmbient.normal psi) H E3) theta0) ∈ primarySeries)
    (ordinary : Irr (Subgroup.subgroupOf (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) (actualLower (CyclicAutomorphismAmbient.normal psi) H E3)) → (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) → ℂ)
    (hOrdinary : ∀ beta ∈ primarySeries, FiniteBimoduleContractionR8.contract
      (ClassicalCompactSupportInterfaceR8.eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData skew).target ell (TrialityOriginalSkewSourceR50.comparisonData skew).targetAction)
      (beta : _ → ℂ)=ordinary beta)
    (hRadical : ∀ beta ∈ primarySeries, ∃ shift : ℕ, FiniteBimoduleContractionR8.contract
      (ClassicalCompactSupportInterfaceR8.eulerTrace C
        (TrialityOriginalPrimarySchemeSourceR50.geometry (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) (actualLower (CyclicAutomorphismAmbient.normal psi) H E3) G3) ell
        (TrialityOriginalNormalDLR50.originalTranslation (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) (actualLower (CyclicAutomorphismAmbient.normal psi) H E3) G3))
      (beta : _ → ℂ)=fun n => (-1 : ℂ)^shift * FiniteBimoduleContractionR8.contract
        (ClassicalCompactSupportInterfaceR8.eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData skew).source ell (TrialityOriginalSkewSourceR50.comparisonData skew).sourceAction)
        (beta : _ → ℂ) n)
    (hselected : ordinary (VirtualFiberProduct.pullbackIrr (TrialityPrimaryFiniteLeviLocalR48.lowerNormalOriginal (CyclicAutomorphismAmbient.normal psi) H E3) theta0)=fun n => (-1 : ℂ)^normalSign * (normalCharacter (CyclicAutomorphismAmbient.normal psi) (originalCharacter psi chi) (actualUpper (CyclicAutomorphismAmbient.normal psi) E3) (le_quotientPreimage (CyclicAutomorphismAmbient.normal psi) E3)) n)
    (hBrauer : ∀ (J : Type) [Group J] [Finite J], BrauerRealisationInput J)
    (hcomp : Em.IsComplement' E3),
    ∃ Q : CyclotomicMatchedPairRealization (fixedPoints k F) chi.realization (characterStabilizer chi),
      Q.pair.alpha.field=theta.field := by
  intro lowerData theta0 Em E3 u huH m hperiod horder hgen Dm G3 C ell
    normalSign hp hInt skew hSupport hIso primarySeries hthetaSeries ordinary
    hOrdinary hRadical hselected hBrauer hcomp
  have hproper := TrialityOriginalFiniteOrderProperR50.proper_of_original_coordinates
    psi H (fixedMap k (D.inclusion x) FL F hFL)
    (fixedMap_injective k (D.inclusion x) FL F hFL)
    lowerData.lower lowerData.lower_val
    (TrialityOriginalFiniteOrderProperR50.original_finite_orders_ne
      p qSize rootCount hqSize hcount hSOrder hLOrder)
  obtain ⟨Q,hfield⟩ :=
    TrialityNontoralOriginalInvariantMatchedR50.original_nontoral_from_original_invariance
      phi f recognition chi psi hpsi H lowerData.cover theta0 Em E3 u huH m
      hperiod horder hgen Dm G3 C ell normalSign hp hInt Dm.fields skew hSupport hIso
      primarySeries hthetaSeries ordinary hOrdinary hRadical hselected hBrauer
      lowerData.lower_invariant hcomp hproper
  refine ⟨Q,?_⟩
  exact hfield.trans (VirtualCentralizer.pullbackIrr_field lowerData.lower theta)

set_option pp.maxSteps 20000 in
#check original_nontoral_from_normalizer_and_orders
end Feit.TrialityNontoralOriginalNormalizerMatchedR50
