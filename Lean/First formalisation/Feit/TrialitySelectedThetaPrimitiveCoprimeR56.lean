import Lean.LibrarySuggestions.Basic
import Feit.TrialitySelectedThetaPrimitiveSourceR56
import Feit.TrialityOriginalPacketCoprimeR56

/-! On the single selected sign/theta and its literal R49 packet, construct
the finite-Levi source from primitive cohomology and normal-only comparison
data. The retained source constructor derives fields and both invariances.
No Source record or matched-pair outcome is a premise. Same original
geometry, actual cohomological comparisons and finite properness remain
explicit; this is the coprime/no-primary application only. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialitySelectedThetaPrimitiveCoprimeR56
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12 FiniteModelFixedActionR12
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open CyclicAutomorphismAmbient E6O7AlgebraicSeriesPairR45
open TrialityCoprimeOriginalPairSeedR45 TrialityOriginalFullRealizationR48
open TrialityCoprimeOriginalComplementR45 VirtualFiberProduct CharacterExtensions
open TrialitySelectedThetaCoprimeR56

local instance rawFinite {S : Type} [Group S] [Fintype S]
    (psi : MulAut S) (E : Subgroup (Ambient psi ⧸ normal psi))
    (u : actualUpper (normal psi) E) :
    Finite ((actualNormal (normal psi) E) ⋊[action (normal psi) E u]
      (complement (normal psi) E u)) :=
  Finite.of_equiv ((actualNormal (normal psi) E) × complement (normal psi) E u)
    SemidirectProduct.equivProd.symm

/-- Primitive source application at the SAME selected theta and corrected packet. -/
theorem original_selected_from_primitive_coprime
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
    {p : ℕ} [CharP k p] :
    let choice := selected k F FL FD dualLevi semisimple upperSeries series R hDL hGalois t ht hFt connected hconnected hLevi chi hmember
    let H := (((SelectorStabilizerGeometryR2.automorphisms choice.val.2).comap (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper)).map (MulAction.stabilizer (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) x).subtype)
    let data := TrialityOriginalCyclicDataR49.original_data K k G sigma F m hroot hDomainG D x representative himage FL hLang hDomainL hFL hcomm hupper
      FD series dualOperator hcov hrational t y0 tauL hrep hsquare hTauDominant hLeviReduced z hz hdual
      hinner q hq iDual Lstar qstar hqstar quotientDual hfaithful hcentral htransport
      hpartition R chi choice.val.2 choice.val.1.toNat choice.property.1 choice.property.2.1
      choice.property.2.2.2 hR phi period recognition hsub H rfl haorder
    let a0 := FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG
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
      normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) ⊓ H < normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) →
      ∃ (b : Bool) (theta : Irr (fixedPoints k FL))
        (P : CyclotomicMatchedPairRealization (fixedPoints k F) chi.realization (characterStabilizer chi)),
        b = choice.val.1 ∧ theta = choice.val.2 ∧ theta ∈ series t ∧
        (∀ n, chi n = ((-1 : cyclotomicClosure)^b.toNat * R theta.closureValue n : ℂ)) ∧
        chi.field ≤ theta.field ∧ P.pair.alpha.field = theta.field := by
  intro choice H data a0 E am bm hbm Nm Hm Gm C ell hp hInt skew hSupport hIso
    hOrdinary hRadical hBrauer hproper
  let Dm : TrialityFiniteLeviOriginalLocalR48.Source
      (N := normal a0) (H := H) (E := E)
      (u := data.upper) (huH := data.upper_mem)
      (k := k) (p := p) (chi := originalCharacter a0 chi)
      (theta := pullbackIrr data.lower choice.val.2) :=
    TrialitySelectedThetaPrimitiveSourceR56.original_selected_source
      K k G sigma F m hroot hDomainG D x representative himage FL hLang hDomainL hFL hcomm hupper
      FD series dualOperator hcov hrational t y0 tauL hrep hsquare hTauDominant hLeviReduced z hz hdual
      hinner q hq iDual Lstar qstar hqstar quotientDual hfaithful hcentral htransport
      hpartition R dualLevi semisimple upperSeries hDL hGalois ht hFt connected hconnected hLevi
      chi hmember hR phi period recognition hsub haorder
      Gm C ell hp hInt skew hSupport hIso hOrdinary hRadical hBrauer
  obtain ⟨P, hfield⟩ :=
    TrialityOriginalPacketCoprimeR56.original_packet_full_stabilizer
      phi period recognition chi a0 hsub H choice.val.2
      (fixedMap k (D.inclusion x) FL F hFL) m data (k := k) (p := p) Dm hproper
  exact ⟨choice.val.1, choice.val.2, P, rfl, rfl, choice.property.1,
    choice.property.2.1, choice.property.2.2.1, hfield⟩

end Feit.TrialitySelectedThetaPrimitiveCoprimeR56

-- Persistently exclude this name component from automated premise indexing only.
-- The theorem remains public and available for explicit named applications.
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "original_selected_from_primitive_coprime"
