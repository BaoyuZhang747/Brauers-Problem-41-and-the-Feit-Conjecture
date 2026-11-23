import Feit.TrialityOriginalCyclicDataR49

/-! Preserve the geometric witnesses of the original theta normalization.
The SAME corrected upper and lower coordinates form the OriginalData projection.
Choice is made only after retaining the scheme powers, norm and Lang witnesses;
no equality with the older choice of original_data is asserted. This module
constructs no scheme automorphism for positive Frobenius and no cohomology actor. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalGeometricPacketR57
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12 FiniteModelFixedActionR12
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open CyclicAutomorphismAmbient E6O7AlgebraicSeriesPairR45
open TrialityCoprimeOriginalPairSeedR45 TrialityOriginalFullRealizationR48
open TrialityCoprimeOriginalComplementR45 VirtualFiberProduct CharacterExtensions
open TrialityOriginalCyclicDataR49

/-- The retained corrected-root witnesses and their exact finite packet. -/
structure OriginalGeometricData
    (k : Type) [Field k]
    (G L : Grp (Over (Spec (CommRingCat.of k)))) (i : L ⟶ G)
    (sigma F : End G) (FL tauL : End L)
    (hFL : FL ≫ i=i ≫ F) (y0 : fixedPoints k F)
    (a0 : MulAut (fixedPoints k F)) (H : Subgroup (Ambient a0))
    (theta : Irr (fixedPoints k FL)) (m : ℕ) where
  data : OriginalData a0 H theta (fixedMap k i FL F hFL) m
  b : fixedPoints k FL
  h : fixedPoints k F
  upper_word : (data.upper : Ambient a0)=
    (⟨fixedMap k i FL F hFL b*y0,generatorAut a0⟩ : Ambient a0)
  upper_projection : QuotientGroup.mk' (normal a0) (data.upper : Ambient a0)=generator a0
  levi_power : (innerEnd k L b.val*tauL)^m=FL
  ambient_power : (innerEnd k G (pointMap k i b.val*y0.val)*sigma)^m=F
  norm_one : LangNormCarrier.twistedProduct (pointEnd k sigma) (pointMap k i b.val*y0.val) m=1
  lang_word : h.val⁻¹*pointEnd k sigma h.val=pointMap k i b.val*y0.val
  inner_conjugacy : (GroupSchemeImageNormalizerR8.innerHom k G h.val).symm.conj sigma=
    innerEnd k G (pointMap k i b.val*y0.val)*sigma

/-- One original normalization and one original lower-coordinate construction,
retaining the witnesses before projecting to the finite packet. -/
def original_geometric_data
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
    (haorder : orderOf (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)=m) :
    OriginalGeometricData k G (D.group x) (D.inclusion x) sigma F FL tauL hFL y0
      (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) H theta m := by
  classical
  apply Classical.choice
  let a0 := (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)
  have hchi : Irr.automorphism a0 chi=chi :=
    TrialityOriginalCyclicActorR49.generator_fixed phi chi a0 hsub
  let lower := original_lower_data K k G sigma F m hroot hDomainG D x representative himage FL hLang hDomainL hFL hcomm hupper
      FD series dualOperator hcov hrational t y0 tauL hrep hsquare hTauDominant hLeviReduced z hz hdual
      hinner q hq iDual Lstar qstar hqstar quotientDual hfaithful hcentral htransport
      hpartition R chi theta sign htheta heq hunique hR phi period recognition hsub H hH haorder
  have hnorm :=
    TrialityOriginalThetaNormalizationR46.exists_original_theta_normalization
      K k G sigma F m hroot hDomainG D x representative himage FL hFL hcomm hupper
      FD series dualOperator hcov hrational t hLang hDomainL tauL y0 hrep hsquare
      hTauDominant hLeviReduced z hz hdual hinner q hq iDual Lstar qstar hqstar
      quotientDual hfaithful hcentral htransport haorder
      hpartition R chi theta sign hchi htheta heq hunique hR
  rcases hnorm with ⟨b,h,w,hw,hU,hpow,hord,hproj0,hrest⟩
  rcases hrest with ⟨hLeviPower,hAmbientPower,hNorm,hLangWord,hConjugacy⟩
  let u : actualUpper (normal a0) (⊤ : Subgroup (Ambient a0 ⧸ normal a0)) := ⟨w,by trivial⟩
  have huH : (u : Ambient a0)∈H := hH.symm ▸ hU
  have huperiod : u^m=1 := Subtype.ext hpow
  have hproj : (preimageMap (normal a0) (⊤ : Subgroup (Ambient a0 ⧸ normal a0)) u).val=generator a0 := hproj0
  have horder : orderOf (preimageMap (normal a0) (⊤ : Subgroup (Ambient a0 ⧸ normal a0)) u)=m := by
    calc
      _=orderOf ((preimageMap (normal a0) (⊤ : Subgroup (Ambient a0 ⧸ normal a0)) u).val) :=
        (orderOf_injective (⊤ : Subgroup (Ambient a0 ⧸ normal a0)).subtype
          Subtype.val_injective _).symm
      _=orderOf (generator a0) := congrArg orderOf hproj
      _=m := (generator_order a0).trans haorder
  have hgen : Subgroup.zpowers (preimageMap (normal a0) (⊤ : Subgroup (Ambient a0 ⧸ normal a0)) u)=⊤ := by
    apply top_unique
    intro q _
    have hspan : q.val∈Subgroup.zpowers (generator a0) :=
      generator_spans a0 q.val
    have hzspan : ∃ z : ℤ, (generator a0)^z=q.val :=
      Subgroup.mem_zpowers_iff.mp hspan
    rcases hzspan with ⟨z,hz⟩
    apply Subgroup.mem_zpowers_iff.mpr
    refine ⟨z,Subtype.ext ?_⟩
    change (preimageMap (normal a0) (⊤ : Subgroup (Ambient a0 ⧸ normal a0)) u).val^z=q.val
    rw [hproj]
    exact hz
  let data : OriginalData a0 H theta (fixedMap k (D.inclusion x) FL F hFL) m := {
    lower := lower.lower
    lower_val := lower.lower_val
    cover := lower.cover
    lower_invariant := lower.lower_invariant
    upper := u
    upper_mem := huH
    upper_period := huperiod
    quotient_order := horder
    quotient_gen := hgen }
  exact ⟨{
    data := data
    b := b
    h := h
    upper_word := hw
    upper_projection := hproj0
    levi_power := hLeviPower
    ambient_power := hAmbientPower
    norm_one := hNorm
    lang_word := hLangWord
    inner_conjugacy := hConjugacy }⟩

end Feit.TrialityOriginalGeometricPacketR57
