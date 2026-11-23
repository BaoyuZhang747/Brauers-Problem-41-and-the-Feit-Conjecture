import Feit.TrialityPrimaryFiniteLeviLocalR48

/-! Original triality non-toral Step3: precise compact-support data on the
complementary factor and on the genuine, possibly nonsplit primary factor
construct BOTH original local pairs. Cyclic joining preserves all four
restrictions and supplies a common quotient line on the full groups.
The A1/A1^3 fixed-parabolic geometry and its normal DL comparison remain
precise cited source applications; A2 Step4 and toral Step5 are separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityNontoralFiniteLeviConclusionR48
open CharacterExtensions TrialityCoprimeOriginalComplementR45

variable {A : Type} [Group A] [Finite A]
  (N H : Subgroup A) [N.Normal] (hcover : N ⊔ H=⊤)
  (chi : Irr N) (theta : Irr (N.subgroupOf H))
  (Em E3 : Subgroup (A ⧸ N))

@[irreducible] def Conclusion : Prop :=
    ∃ Xm : OnPreimage N chi Em,
    ∃ Ym : OnPreimage (N.subgroupOf H) theta
        (Em.comap (commonQuotientEquiv N H hcover).toMonoidHom),
    ∃ X3 : OnPreimage N chi E3,
    ∃ Y3 : OnPreimage (N.subgroupOf H) theta
        (E3.comap (commonQuotientEquiv N H hcover).toMonoidHom),
    ∃ (Xfull : CharacterExtensions N chi) (Yfull : CharacterExtensions (N.subgroupOf H) theta),
      restrictionToPreimage N chi Em Xfull=Xm ∧
      restrictionToPreimage N chi E3 Xfull=X3 ∧
      restrictionToPreimage (N.subgroupOf H) theta
        (Em.comap (commonQuotientEquiv N H hcover).toMonoidHom) Yfull=Ym ∧
      restrictionToPreimage (N.subgroupOf H) theta
        (E3.comap (commonQuotientEquiv N H hcover).toMonoidHom) Yfull=Y3 ∧
      ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        FixesFieldInCyclotomicClosure theta.field tau → ∃ line : A ⧸ N →* ℂˣ,
          (∀ a : A, (tau (Xfull.val.closureValue a) : ℂ)=
            (line (QuotientGroup.mk' N a) : ℂ)*Xfull a) ∧
          (∀ h : H, (tau (Yfull.val.closureValue h) : ℂ)=
            (line (QuotientGroup.mk' N (h : A)) : ℂ)*Yfull h)

#check Conclusion

theorem original_nontoral_conclusion_from_compact_support
    [IsCyclic (A ⧸ N)] {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    (u : actualUpper N Em) (huH : (u : A)∈H)
    (m : ℕ) (hperiod : u^m=1) (horder : orderOf (preimageMap N Em u)=m)
    (hgen : Subgroup.zpowers (preimageMap N Em u)=⊤)
    (Dm : TrialityFiniteLeviOriginalLocalR48.Source
      (N := N) (H := H) (E := Em) (u := u) (huH := huH)
      (k := k) (p := p) (chi := chi) (theta := theta))
    (D3 : TrialityPrimaryFiniteLeviLocalR48.Source N H E3 chi theta (k := k) (p := p))
    (hinvChi : ∀ a n, chi (conjugationAction N a n)=chi n)
    (hinvTheta : ∀ h t, theta (conjugationAction (N.subgroupOf H) h t)=theta t)
    (hcomp : Em.IsComplement' E3) :
    Conclusion N H hcover chi theta Em E3 := by
  have hm := TrialityFiniteLeviOriginalLocalR48.original_local_pair_from_compact_support
    N H Em hcover u huH m hperiod horder hgen chi theta Dm
  have h3 := TrialityPrimaryFiniteLeviLocalR48.original_primary_pair_from_compact_support
    N H E3 hcover chi theta D3
  unfold TrialityFiniteLeviOriginalLocalR48.LocalConclusion at hm h3
  obtain ⟨Xm,Ym,hm⟩ := hm
  obtain ⟨X3,Y3,h3⟩ := h3
  unfold Conclusion
  refine ⟨Xm,Ym,X3,Y3,?_⟩
  exact CyclicJoining.cyclic_joining N H hcover chi theta (Dm.brauer A) (Dm.brauer H)
    hinvChi hinvTheta Dm.fields Em E3 hcomp Xm X3 Ym Y3 hm h3

#check original_nontoral_conclusion_from_compact_support
end Feit.TrialityNontoralFiniteLeviConclusionR48
