import Feit.TrialityOriginalSignedLeviSelectionR55
import Feit.TrialityOriginalCyclicDataR49

/-! Select the original sign/theta once from the precise signed-series input.
The same selection supplies the literal theta-normalizer and retained R49
lower/upper coordinates. The finite-Levi source is required only at those
computed choices. No source factory, matched-pair continuation or equality
of distinguished cyclic generators is assumed. Actual original model and
cohomological source application, finite properness and primary cases remain
separate obligations. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialitySelectedThetaCoprimeR56
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12 FiniteModelFixedActionR12
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open CyclicAutomorphismAmbient E6O7AlgebraicSeriesPairR45
open TrialityCoprimeOriginalPairSeedR45 TrialityOriginalFullRealizationR48
open TrialityCoprimeOriginalComplementR45 VirtualFiberProduct CharacterExtensions

section Selection
variable (k : Type) [Field k]
  {G L : Grp (Over (Spec (CommRingCat.of k)))} (F : End G) (FL : End L)
  [Finite (fixedPoints k F)] [Finite (fixedPoints k FL)]
  {D : Type} [Group D] (FD : D →* D) (Lstar : Subgroup D)
  (semisimple : Set D)
  (upperSeries : D → Set (Irr (fixedPoints k F)))
  (lowerSeries : D → Set (Irr (fixedPoints k FL)))
  (R : (fixedPoints k FL → cyclotomicClosure) →ₗ[cyclotomicClosure]
    (fixedPoints k F → cyclotomicClosure))

/-- A single internally selected sign/character with its exact source properties. -/
def selected
    (hDL : ∀ t ∈ semisimple, FD t = t →
      Subgroup.centralizer ({t} : Set D) ⊓ SkewFixedPoints.fixedSubgroup FD ≤ Lstar →
      ∀ xi : Irr (fixedPoints k F), xi ∈ upperSeries t →
      ∃ b : Bool, ∃! theta : Irr (fixedPoints k FL), theta ∈ lowerSeries t ∧
        ∀ x, xi x = ((-1 : cyclotomicClosure)^b.toNat * R theta.closureValue x : ℂ))
    (hGalois : ∀ t ∈ semisimple, FD t = t →
      ∀ theta : Irr (fixedPoints k FL), theta ∈ lowerSeries t →
      ∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) x,
        R (fun y => sigma (theta.closureValue y)) x = sigma (R theta.closureValue x))
    (t : D) (ht : t ∈ semisimple) (hFt : FD t = t)
    (connected : Subgroup D)
    (hconnected : Subgroup.centralizer ({t} : Set D) = connected)
    (hLevi : connected ≤ Lstar)
    (chi : Irr (fixedPoints k F)) (hchi : chi ∈ upperSeries t) :
    {choice : Bool × Irr (fixedPoints k FL) //
      choice.2 ∈ lowerSeries t ∧
      (∀ x, chi x = ((-1 : cyclotomicClosure)^choice.1.toNat * R choice.2.closureValue x : ℂ)) ∧
      chi.field ≤ choice.2.field ∧
      (∀ beta : Irr (fixedPoints k FL), beta ∈ lowerSeries t →
        (∀ x, chi x = ((-1 : cyclotomicClosure)^choice.1.toNat * R beta.closureValue x : ℂ)) →
        beta = choice.2)} := by
  classical
  let h := TrialityOriginalSignedLeviSelectionR55.exists_original_theta
    k F FL FD Lstar semisimple upperSeries lowerSeries R hDL hGalois
    t ht hFt connected hconnected hLevi chi hchi
  let b := Classical.choose h
  let theta := Classical.choose (Classical.choose_spec h)
  exact ⟨(b, theta), Classical.choose_spec (Classical.choose_spec h)⟩

end Selection

/-- The selected original character feeds the SAME computed R49 packet.
The source argument is at that one packet, not a function producing sources
or matched pairs for arbitrary choices. The exported pair has the original
full character stabilizer and the selected lower character's field. -/
theorem original_selected_coprime_full_stabilizer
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
    ∀ (Dm : TrialityFiniteLeviOriginalLocalR48.Source
      (N := normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) (H := H)
      (E := (⊤ : Subgroup (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) ⧸ normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))))
      (u := data.upper) (huH := data.upper_mem)
      (k := k) (p := p) (chi := originalCharacter (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) chi)
      (theta := pullbackIrr data.lower choice.val.2)),
      normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) ⊓ H < normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) →
      ∃ (b : Bool) (theta : Irr (fixedPoints k FL))
        (P : CyclotomicMatchedPairRealization (fixedPoints k F) chi.realization (characterStabilizer chi)),
        b = choice.val.1 ∧ theta = choice.val.2 ∧ theta ∈ series t ∧
        (∀ n, chi n = ((-1 : cyclotomicClosure)^b.toNat * R theta.closureValue n : ℂ)) ∧
        chi.field ≤ theta.field ∧ P.pair.alpha.field = theta.field := by
  dsimp only
  intro Dm hproper
  let choice := selected k F FL FD dualLevi semisimple upperSeries series R hDL hGalois t ht hFt connected hconnected hLevi chi hmember
  let H := (((SelectorStabilizerGeometryR2.automorphisms choice.val.2).comap (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper)).map (MulAction.stabilizer (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) x).subtype)
  obtain ⟨P, hfield⟩ := TrialityOriginalCyclicDataR49.original_coprime_full_stabilizer
      K k G sigma F m hroot hDomainG D x representative himage FL hLang hDomainL hFL hcomm hupper
      FD series dualOperator hcov hrational t y0 tauL hrep hsquare hTauDominant hLeviReduced z hz hdual
      hinner q hq iDual Lstar qstar hqstar quotientDual hfaithful hcentral htransport
      hpartition R chi choice.val.2 choice.val.1.toNat choice.property.1 choice.property.2.1
      choice.property.2.2.2 hR phi period recognition hsub H rfl haorder Dm hproper
  exact ⟨choice.val.1, choice.val.2, P, rfl, rfl, choice.property.1,
    choice.property.2.1, choice.property.2.2.1, hfield⟩

end Feit.TrialitySelectedThetaCoprimeR56
