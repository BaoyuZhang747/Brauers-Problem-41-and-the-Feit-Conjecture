import Feit.TrialityOriginalCoprimeOpaqueSourceR51

/-! Final original T3 caller with the SAME coprime source constructed internally.
The actual original lower-data producer supplies its lower equivalence and
theta invariance; the selected actor supplies upper invariance. The SAME
original R supplies the signed normal comparison and coefficient-field
containment. Primitive scheme/skew maps on the literal coprime model and
universal original-series ordinary/radical clauses replace the bundled Dm.
Primary and coprime geometries remain separate; no stable/varying variety
identification or new background/source inhabitant is asserted. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityNontoralOriginalCoprimeGeometryMatchedR50
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open CyclicAutomorphismAmbient E6O7AlgebraicSeriesPairR45
open TrialityCoprimeOriginalPairSeedR45 TrialityOriginalFullRealizationR48
open TrialityCoprimeOriginalComplementR45 VirtualFiberProduct CharacterExtensions

local instance rawFinite {S : Type} [Group S] [Fintype S]
    (psi : MulAut S) (E : Subgroup (Ambient psi ⧸ normal psi))
    (u : actualUpper (normal psi) E) :
    Finite ((actualNormal (normal psi) E) ⋊[action (normal psi) E u]
      (complement (normal psi) E u)) :=
  Finite.of_equiv ((actualNormal (normal psi) E) × complement (normal psi) E u)
    SemidirectProduct.equivProd.symm

theorem original_nontoral_from_original_coprime_geometry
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
    (hGalois : ∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (n : fixedPoints k F),
      R (fun l => sigma (theta.closureValue l)) n=sigma (R theta.closureValue n))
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
    ∀ (Em E3 : Subgroup ((CyclicAutomorphismAmbient.Ambient psi) ⧸ (CyclicAutomorphismAmbient.normal psi))),
    let primarySeries := TrialityOriginalPrimaryOrdinaryR50.primarySeries
      psi H E3 lowerData.lower (series t)
    let ordinary := TrialityOriginalPrimaryOrdinaryR50.ordinary psi H E3 lowerData.lower R
    ∀ (u : actualUpper (CyclicAutomorphismAmbient.normal psi) Em) (huH : (u : (CyclicAutomorphismAmbient.Ambient psi))∈H)
    (m : ℕ) (hperiod : u^m=1) (horder : orderOf (preimageMap (CyclicAutomorphismAmbient.normal psi) Em u)=m)
    (hgen : Subgroup.zpowers (preimageMap (CyclicAutomorphismAmbient.normal psi) Em u)=⊤),
    let am := TrialityCoprimeOriginalComplementR45.action
      (CyclicAutomorphismAmbient.normal psi) Em u
    let bm := TrialityCoprimeOriginalLowerR47.lowerAction
      (CyclicAutomorphismAmbient.normal psi) H Em u huH
    let hbm := TrialityCoprimeOriginalLowerR47.lowerAction_val
      (CyclicAutomorphismAmbient.normal psi) H Em u huH
    let Nm := EvenDOriginalAmbientFibreR44.normal am
    let Hm := EvenDOriginalAmbientFibreR44.lower am
      (actualTorus (CyclicAutomorphismAmbient.normal psi) H Em) bm hbm
    ∀ (Gm : TrialityOriginalPrimarySchemeSourceR50.SchemeData k Nm Hm)
    (G3 : TrialityOriginalPrimarySchemeSourceR50.SchemeData k (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) (actualLower (CyclicAutomorphismAmbient.normal psi) H E3))
    (C : ClassicalCompactSupportInterfaceR8.PublishedCompactSupport k p)
    (ell : ClassicalCompactSupportInterfaceR8.CoefficientPrime p)
    (hp : p.Prime)
    (hInt : ClassicalCompactSupportInterfaceR8.IntegerTraceInput C)
    (skew : TrialityOriginalSkewSourceR50.SkewData k (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) (Subgroup.subgroupOf (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) (actualLower (CyclicAutomorphismAmbient.normal psi) H E3)))
    (hSupport : ClassicalCompactSupportInterfaceR8.SupportInput C)
    (hIso : ClassicalCompactSupportInterfaceR8.IsomorphismTransportInput C)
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
    (skewm : TrialityOriginalSkewSourceR50.SkewData k Nm (Nm.subgroupOf Hm))
    (hOrdinarym : ∀ beta ∈ TrialityOriginalCoprimeSourceR50.coprimeSeries
      psi H Em u huH lowerData.lower (series t),
      FiniteBimoduleContractionR8.contract
        (ClassicalCompactSupportInterfaceR8.eulerTrace C
          (TrialityOriginalSkewSourceR50.comparisonData skewm).target ell
          (TrialityOriginalSkewSourceR50.comparisonData skewm).targetAction)
        (beta : _ → ℂ)=
          TrialityOriginalCoprimeSourceR50.ordinary psi H Em u huH lowerData.lower R beta)
    (hRadicalm : ∀ beta ∈ TrialityOriginalCoprimeSourceR50.coprimeSeries
      psi H Em u huH lowerData.lower (series t), ∃ shift : ℕ,
      FiniteBimoduleContractionR8.contract
        (ClassicalCompactSupportInterfaceR8.eulerTrace C
          (TrialityOriginalPrimarySchemeSourceR50.geometry Nm Hm Gm) ell
          (TrialityOriginalNormalDLR50.originalTranslation Nm Hm Gm))
        (beta : _ → ℂ)=fun n => (-1 : ℂ)^shift * FiniteBimoduleContractionR8.contract
          (ClassicalCompactSupportInterfaceR8.eulerTrace C
            (TrialityOriginalSkewSourceR50.comparisonData skewm).source ell
            (TrialityOriginalSkewSourceR50.comparisonData skewm).sourceAction)
          (beta : _ → ℂ) n)
    (hBrauer : ∀ (J : Type) [Group J] [Finite J], BrauerRealisationInput J)
    (hcomp : Em.IsComplement' E3),
    ∃ Q : CyclotomicMatchedPairRealization (fixedPoints k F) chi.realization (characterStabilizer chi),
      Q.pair.alpha.field=theta.field := by
  intro lowerData theta0 Em E3 primarySeries ordinary u huH m hperiod horder hgen
    am bm hbm Nm Hm Gm G3 C ell hp hInt skew hSupport hIso hOrdinary hRadical
    skewm hOrdinarym hRadicalm hBrauer hcomp
  let Dm := TrialityOriginalCoprimeOpaqueSourceR51.originalSource
    psi H Em u huH lowerData.lower phi chi hpsi theta (series t) htheta R sign heq
    hGalois lowerData.lower_invariant Gm C ell hp hInt skewm hSupport hIso
    hOrdinarym hRadicalm hBrauer
  exact TrialityNontoralOriginalOrdinaryMatchedR50.original_nontoral_from_original_ordinary
    k G F psi D x representative himage FL hFL hcomm hupper FD series dualOperator
    hcov hrational t y0 sigma tauL hrep hsquare hTauDominant hLeviReduced z hz hdual
    hinner q hq iDual Lstar qstar hqstar quotientDual hfaithful hcentral htransport
    hpartition R chi theta sign htheta heq hunique hR H hH phi f recognition hpsi
    qSize rootCount hqSize hcount hSOrder hLOrder
    Em E3 u huH m hperiod horder hgen Dm G3 C ell hp hInt skew hSupport hIso
    hOrdinary hRadical hBrauer hcomp

-- Check the exact exported theorem without expanding its large dependent type.
-- Serialized type/value and axiom checks remain in the first separate own audit.
run_cmd do
  let .thmInfo _ ← Lean.getConstInfo
    `Feit.TrialityNontoralOriginalCoprimeGeometryMatchedR50.original_nontoral_from_original_coprime_geometry
    | throwError "Missing original coprime geometry theorem export"
  Lean.logInfo "FEIT_EXPORT_EXISTS original_nontoral_from_original_coprime_geometry"
end Feit.TrialityNontoralOriginalCoprimeGeometryMatchedR50
