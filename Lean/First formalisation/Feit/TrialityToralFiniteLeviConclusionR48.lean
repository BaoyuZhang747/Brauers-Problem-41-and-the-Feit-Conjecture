import Feit.TrialityFiniteLeviOriginalLocalR48
import Feit.TrialityTorusOriginalConclusionR44

/-! Original toral T2-to-T5 conclusion at the B/C input boundary. The same
finite-Levi compact-support source constructs the complementary local pair;
the original signed DL operator and rational inverter construct the genuine
possibly nonsplit odd-primary pair. Existing cyclic joining then gives the
same full extensions, their exact restrictions and the common Galois line.
No local pair, extension or return conclusion is an input. This avoids
re-expanding the already-retained underlying scheme construction. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityToralFiniteLeviConclusionR48
open CharacterExtensions TrialityCoprimeOriginalComplementR45
open TrialityTorusOriginalLowerR44 TrialityTorusOriginalPreimageR44
open TrialityTorusOriginalConclusionR44

variable {A : Type} [Group A] [Finite A]
  (S B : Subgroup A) [S.Normal] (T : Subgroup B) [T.Normal] (theta : Irr T)
  (hintersection : pairStabilizer T theta ⊓ (originalProjection S B).ker = T)
  (hcover : S ⊔ originalLower B T theta = ⊤) (chi : Irr S)
  (E3 Em : Subgroup (A ⧸ S)) [IsCyclic (A ⧸ S)]
local notation "H" => originalLower B T theta
local notation "th" => originalTheta S B T theta hintersection

@[irreducible] def Conclusion : Prop :=
    ∃ Xm : OnPreimage S chi Em,
    ∃ Ym : OnPreimage (S.subgroupOf H) th
        (Em.comap (commonQuotientEquiv S H hcover).toMonoidHom),
    ∃ X3 : OnPreimage S chi E3,
      X3.val.field = chi.field ∧
    ∃ Y3 : OnPreimage (S.subgroupOf H) th
        (E3.comap (commonQuotientEquiv S H hcover).toMonoidHom),
      Y3.val.field = theta.field ∧
    ∃ (Xfull : CharacterExtensions S chi) (Yfull : CharacterExtensions (S.subgroupOf H) th),
      restrictionToPreimage S chi Em Xfull = Xm ∧
      restrictionToPreimage S chi E3 Xfull = X3 ∧
      restrictionToPreimage (S.subgroupOf H) th
        (Em.comap (commonQuotientEquiv S H hcover).toMonoidHom) Yfull = Ym ∧
      restrictionToPreimage (S.subgroupOf H) th
        (E3.comap (commonQuotientEquiv S H hcover).toMonoidHom) Yfull = Y3 ∧
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure),
        FixesFieldInCyclotomicClosure theta.field tau → ∃ line : A ⧸ S →* ℂˣ,
          (∀ a : A, (tau (Xfull.val.closureValue a) : ℂ) =
            (line (QuotientGroup.mk' S a) : ℂ) * Xfull a) ∧
          (∀ h : H, (tau (Yfull.val.closureValue h) : ℂ) =
            (line (QuotientGroup.mk' S (h : A)) : ℂ) * Yfull h)

#check Conclusion

theorem original_toral_conclusion_from_finite_levi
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
    (hcomp : Em.IsComplement' E3) :
    Conclusion S B T theta hintersection hcover chi E3 Em := by
  have hlocal := TrialityFiniteLeviOriginalLocalR48.original_local_pair_from_compact_support
    (N := S) («H» := H) (E := Em) (hcover := hcover) (u := u) (huH := huH)
    (m := m) (hperiod := hperiod) (horder := horder) (hgen := hgen)
    (chi := chi) (theta := th) D
  unfold TrialityFiniteLeviOriginalLocalR48.LocalConclusion at hlocal
  obtain ⟨Xm,Ym,hm⟩ := hlocal
  unfold Conclusion
  refine ⟨Xm,Ym,?_⟩
  exact TrialityTorusOriginalConclusionR44.original_toral_conclusion
    S B T theta hintersection hcover chi E3 (D.brauer A) (D.brauer H) hinv j hinverter hpi
    hodd (D.brauer _) hoddE3 (D.brauer _) R degreeSign hchi hGalois hinner Em hcomp Xm Ym hm

#check original_toral_conclusion_from_finite_levi
end Feit.TrialityToralFiniteLeviConclusionR48
