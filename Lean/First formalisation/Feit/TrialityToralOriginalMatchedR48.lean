import Feit.TrialityToralFiniteLeviConclusionR48
import Feit.TrialityOriginalJoinedMatchedR48

/-! The original toral T2-to-T5 producer supplies its SAME full ordinary
pair to the retained final matched construction. The original lower
character and original theta field survive. Precise compact-support and
signed DL inputs are unchanged; no common-return or pair result is assumed.
The actual possibly nonsplit odd-primary subgroup is retained. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityToralOriginalMatchedR48
open CharacterExtensions TrialityCoprimeOriginalComplementR45
open TrialityTorusOriginalLowerR44 TrialityTorusOriginalPreimageR44
open TrialityTorusOriginalConclusionR44 CoprimeMultiplicitySourceGeometryR2

variable {A : Type} [Group A] [Finite A]
  (S B : Subgroup A) [S.Normal] (T : Subgroup B) [T.Normal] (theta : Irr T)
  (hintersection : pairStabilizer T theta ⊓ (originalProjection S B).ker = T)
  (hcover : S ⊔ originalLower B T theta = ⊤) (chi : Irr S)
  (E3 Em : Subgroup (A ⧸ S)) [IsCyclic (A ⧸ S)]
local notation "H" => originalLower B T theta
local notation "th" => originalTheta S B T theta hintersection

include hcover in
theorem original_toral_matched_from_finite_levi
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    (u : actualUpper S Em) (huH : (u : A)∈H)
    (m : ℕ) (hperiod : u^m=1) (horder : orderOf (preimageMap S Em u)=m)
    (hgen : Subgroup.zpowers (preimageMap S Em u)=⊤)
    (D : TrialityFiniteLeviOriginalLocalR48.Source
      (N := S) («H» := H) (E := Em) (u := u) (huH := huH)
      (k := k) (p := p) (chi := chi) (theta := th))
    (hinv : ∀ a : A, ∀ n : S, chi (conjugationAction S a n) = chi n)
    (j : B) (hinverter : ∀ t : T, conjugationAction T j t = t⁻¹)
    (hpi : originalProjection S B j = 1)
    [IsCyclic (primaryLower T theta (originalProjection S B) E3 ⧸
      T.subgroupOf (primaryLower T theta (originalProjection S B) E3))]
    (hodd : Odd (Nat.card (primaryLower T theta (originalProjection S B) E3 ⧸
      T.subgroupOf (primaryLower T theta (originalProjection S B) E3))))
    (hoddE3 : Odd (Nat.card E3))
    (R : (T → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (degreeSign : ℕ)
    (hchi : ∀ x, chi x = ((-1 : cyclotomicClosure)^degreeSign * R theta.closureValue x : ℂ))
    (hGalois : ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (x : S),
      R (fun t => tau (theta.closureValue t)) x = tau (R theta.closureValue x))
    (hinner : ∀ x : S,
      R (fun t => theta.closureValue (conjugationAction T j t)) x =
        R theta.closureValue
          (originalInverter S B j hpi * x * (originalInverter S B j hpi)⁻¹))
    (hcomp : Em.IsComplement' E3)
    (hproper : S ⊓ H<S) (hcentral : Subgroup.centralizer (S : Set A)=⊥) :
    ∃ P : CyclotomicMatchedPairData S H chi.realization (conjugationImage S),
      P.alpha=(th).realization.pullbackOfEquiv (intersectionEquiv S H).symm ∧
      P.alpha.field=theta.field := by
  have hc := TrialityToralFiniteLeviConclusionR48.original_toral_conclusion_from_finite_levi
    S B T theta hintersection hcover chi E3 Em u huH m hperiod horder hgen D
    hinv j hinverter hpi hodd hoddE3 R degreeSign hchi hGalois hinner hcomp
  unfold TrialityToralFiniteLeviConclusionR48.Conclusion at hc
  obtain ⟨Xm,Ym,X3,_,Y3,_,X,Y,_,_,_,_,hr⟩ := hc
  have hf : (th).field=theta.field := originalTheta_field S B T theta hintersection
  have hret : ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure (th).field tau → ∃ line : A ⧸ S →* ℂˣ,
        (∀ a : A, (tau (X.val.closureValue a) : ℂ)=
          (line (QuotientGroup.mk' S a) : ℂ)*X a) ∧
        (∀ h : H, (tau (Y.val.closureValue h) : ℂ)=
          (line (QuotientGroup.mk' S (h : A)) : ℂ)*Y h) := by
    intro tau hfix
    exact hr tau (by rwa [hf] at hfix)
  obtain ⟨P,hP,hfield,_,_⟩ := TrialityOriginalJoinedMatchedR48.same_pair_to_matched
    S H hcover hproper hcentral chi th X Y (D.brauer A) (D.brauer H) hret
  exact ⟨P,hP,hfield.trans hf⟩

#check original_toral_matched_from_finite_levi
end Feit.TrialityToralOriginalMatchedR48
