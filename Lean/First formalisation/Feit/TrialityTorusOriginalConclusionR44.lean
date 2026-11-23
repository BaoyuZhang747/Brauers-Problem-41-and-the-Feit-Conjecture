import Feit.TrialityTorusOriginalJoiningR44
import Feit.TrialityTorusOriginalUpperR44

/-! Original toral Step5: the SAME rational inverter is read in the
original upper normal group and in its torus normalizer. The ordinary
signed-DL covariance constructs X3; the literal nonsplit lower construction
constructs Y3. Their exact fields give the trivial common local line, then
the retained canonical join combines them with the previously established
T2 complementary-factor pair. The T1 intersection/supplement, original
operator applicability and T2 pair remain explicit dependencies; no whole
nonisolated or full triality classification is claimed. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.TrialityTorusOriginalConclusionR44
open CharacterExtensions TrialityTorusOriginalLowerR44 TrialityTorusOriginalPreimageR44
open TrialityTorusOriginalJoiningR44

variable {A : Type} [Group A] [Finite A] (S B : Subgroup A) [S.Normal]

def originalInverter (j : B) (hpi : originalProjection S B j = 1) : S :=
  ⟨j, (QuotientGroup.eq_one_iff _).mp hpi⟩

@[simp] theorem originalInverter_val (j : B) (hpi : originalProjection S B j = 1) :
    (originalInverter S B j hpi : A) = (j : A) := rfl

variable (T : Subgroup B) [T.Normal] (theta : Irr T)
  (hintersection : pairStabilizer T theta ⊓ (originalProjection S B).ker = T)
  (hcover : S ⊔ originalLower B T theta = ⊤) (chi : Irr S)
  (E3 : Subgroup (A ⧸ S)) [IsCyclic (A ⧸ S)]
local notation "H" => originalLower B T theta
local notation "th" => originalTheta S B T theta hintersection

theorem original_toral_conclusion
    (hA : BrauerRealisationInput A) (hH : BrauerRealisationInput H)
    (hinv : ∀ a : A, ∀ n : S, chi (conjugationAction S a n) = chi n)
    (j : B) (hinverter : ∀ t : T, conjugationAction T j t = t⁻¹)
    (hpi : originalProjection S B j = 1)
    [IsCyclic (primaryLower T theta (originalProjection S B) E3 ⧸
      T.subgroupOf (primaryLower T theta (originalProjection S B) E3))]
    (hodd : Odd (Nat.card (primaryLower T theta (originalProjection S B) E3 ⧸
      T.subgroupOf (primaryLower T theta (originalProjection S B) E3))))
    (hBrauer3 : BrauerRealisationInput (primaryLower T theta (originalProjection S B) E3))
    (hoddE3 : Odd (Nat.card E3))
    (hUpperBrauer : BrauerRealisationInput (quotientPreimage S E3))
    (R : (T → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (k : ℕ)
    (hchi : ∀ x, chi x = ((-1 : cyclotomicClosure)^k * R theta.closureValue x : ℂ))
    (hGalois : ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (x : S),
      R (fun t => tau (theta.closureValue t)) x = tau (R theta.closureValue x))
    (hinner : ∀ x : S,
      R (fun t => theta.closureValue (conjugationAction T j t)) x =
        R theta.closureValue
          (originalInverter S B j hpi * x * (originalInverter S B j hpi)⁻¹))
    (Em : Subgroup (A ⧸ S)) (hcomp : Em.IsComplement' E3)
    (Xm : OnPreimage S chi Em)
    (Ym : OnPreimage (S.subgroupOf H) th
      (Em.comap (commonQuotientEquiv S H hcover).toMonoidHom))
    (hm : CyclicJoining.LocalCommonReturn S (S.subgroupOf H) chi th
      (commonQuotientEquiv S H hcover) Em Xm Ym) :
    ∃ X3 : OnPreimage S chi E3,
      X3.val.field = chi.field ∧
    ∃ Y3 : OnPreimage (S.subgroupOf H) th
        (E3.comap (commonQuotientEquiv S H hcover).toMonoidHom),
      Y3.val.field = theta.field ∧
    ∃ (X : CharacterExtensions S chi) (Y : CharacterExtensions (S.subgroupOf H) th),
      restrictionToPreimage S chi Em X = Xm ∧
      restrictionToPreimage S chi E3 X = X3 ∧
      restrictionToPreimage (S.subgroupOf H) th
        (Em.comap (commonQuotientEquiv S H hcover).toMonoidHom) Y = Ym ∧
      restrictionToPreimage (S.subgroupOf H) th
        (E3.comap (commonQuotientEquiv S H hcover).toMonoidHom) Y = Y3 ∧
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure),
        FixesFieldInCyclotomicClosure theta.field tau → ∃ ell : A ⧸ S →* ℂˣ,
          (∀ a : A, (tau (X.val.closureValue a) : ℂ) =
            (ell (QuotientGroup.mk' S a) : ℂ) * X a) ∧
          (∀ h : H, (tau (Y.val.closureValue h) : ℂ) =
            (ell (QuotientGroup.mk' S (h : A)) : ℂ) * Y h) := by
  obtain ⟨X3, _, hX3, _, _⟩ := TrialityTorusOriginalUpperR44.original_odd_upper
    S chi theta R k hchi hGalois (originalInverter S B j hpi)
    (conjugationAction T j) hinverter hinner E3 hoddE3 hUpperBrauer hinv
  refine ⟨X3, hX3, ?_⟩
  exact original_toral_join_from_upper S B T theta hintersection hcover chi E3
    hA hH hinv (SignedGaloisOperatorFieldR7.field_le R chi theta k hchi hGalois)
    j hinverter hpi hodd hBrauer3 X3 hX3 Em hcomp Xm Ym hm

end Feit.TrialityTorusOriginalConclusionR44
