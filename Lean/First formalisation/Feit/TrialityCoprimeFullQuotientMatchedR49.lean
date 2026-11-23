import Feit.TrialityFiniteLeviOriginalLocalR48
import Feit.TrialityOriginalJoinedMatchedR48
import Feit.CharacterExtensionRestrictionSurjective

/-! T2 alone when the selected quotient is its coprime factor. The exact
finite-Levi source constructs the pair on the top quotient preimage. Existing
restriction and difference-line theorems transport that SAME pair to A and H;
there is no primary source, primary splitting or common-return input. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityCoprimeFullQuotientMatchedR49
open CharacterExtensions TrialityCoprimeOriginalComplementR45
open CoprimeMultiplicitySourceGeometryR2

theorem original_coprime_full_quotient_matched
    {A : Type} [Group A] [Finite A]
    (N H : Subgroup A) [N.Normal] [IsCyclic (A ⧸ N)]
    (hcover : N ⊔ H=⊤) (chi : Irr N) (theta : Irr (N.subgroupOf H))
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    (u : actualUpper N (⊤ : Subgroup (A ⧸ N))) (huH : (u : A)∈H)
    (m : ℕ) (hperiod : u^m=1)
    (horder : orderOf (preimageMap N ⊤ u)=m)
    (hgen : Subgroup.zpowers (preimageMap N ⊤ u)=⊤)
    (D : TrialityFiniteLeviOriginalLocalR48.Source
      (N := N) (H := H) (E := ⊤) (u := u) (huH := huH)
      (k := k) (p := p) (chi := chi) (theta := theta))
    (hinvChi : ∀ a n, chi (conjugationAction N a n)=chi n)
    (hinvTheta : ∀ h t, theta (conjugationAction (N.subgroupOf H) h t)=theta t)
    (hproper : N ⊓ H<N) (hcentral : Subgroup.centralizer (N : Set A)=⊥) :
    ∃ P : CyclotomicMatchedPairData N H chi.realization (conjugationImage N),
      P.alpha=theta.realization.pullbackOfEquiv (intersectionEquiv N H).symm ∧
      P.alpha.field=theta.field := by
  let e := commonQuotientEquiv N H hcover
  letI : IsCyclic (H ⧸ N.subgroupOf H) :=
    isCyclic_of_injective e.toMonoidHom e.injective
  have hc := TrialityFiniteLeviOriginalLocalR48.original_local_pair_from_compact_support
    N H ⊤ hcover u huH m hperiod horder hgen chi theta D
  unfold TrialityFiniteLeviOriginalLocalR48.LocalConclusion at hc
  obtain ⟨Xm,Ym,hm⟩ := hc
  obtain ⟨X,hX⟩ := restriction_surjective_of_invariant N chi
    (quotientPreimage N ⊤) (le_quotientPreimage N ⊤) hinvChi Xm
  obtain ⟨Y,hY⟩ := restriction_surjective_of_invariant (N.subgroupOf H) theta
    (quotientPreimage (N.subgroupOf H) (Subgroup.comap e.toMonoidHom ⊤))
    (le_quotientPreimage (N.subgroupOf H) (Subgroup.comap e.toMonoidHom ⊤)) hinvTheta Ym
  have hr : ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure theta.field tau → ∃ line : A ⧸ N →* ℂˣ,
        (∀ a : A, (tau (X.val.closureValue a) : ℂ)=
          (line (QuotientGroup.mk' N a) : ℂ)*X a) ∧
        (∀ h : H, (tau (Y.val.closureValue h) : ℂ)=
          (line (QuotientGroup.mk' N (h : A)) : ℂ)*Y h) := by
    intro tau hfix
    let d := difference N chi
      (galois N chi (D.brauer A) tau (fun x hx => hfix x (D.fields hx)) X) X
    let t := difference (N.subgroupOf H) theta
      (galois (N.subgroupOf H) theta (D.brauer H) tau hfix Y) Y
    have he : d=t.comp e.symm.toMonoidHom := by
      have hh := CyclicJoining.difference_agrees_on_factor N (N.subgroupOf H)
        chi theta e (D.brauer A) (D.brauer H) D.fields ⊤ X Y Xm Ym hX hY hm tau hfix
      apply MonoidHom.ext
      intro q
      exact DFunLike.congr_fun hh (⟨q,Subgroup.mem_top q⟩ : (⊤ : Subgroup (A ⧸ N)))
    have ht : d.comp e.toMonoidHom=t := by
      rw [he]
      apply MonoidHom.ext
      intro q
      exact congrArg t (e.symm_apply_apply q)
    have hx := (difference_smul N chi
      (galois N chi (D.brauer A) tau (fun x hx => hfix x (D.fields hx)) X) X).symm
    have hy : galois (N.subgroupOf H) theta (D.brauer H) tau hfix Y=
        (d.comp e.toMonoidHom) • Y := by
      rw [ht]
      exact (difference_smul (N.subgroupOf H) theta _ Y).symm
    refine ⟨d,?_,?_⟩
    · intro a
      calc
        (tau (X.val.closureValue a) : ℂ)=
            galois N chi (D.brauer A) tau (fun x hx => hfix x (D.fields hx)) X a :=
          (galois_apply N chi (D.brauer A) tau _ X a).symm
        _=(d • X) a := congrArg (fun Z : CharacterExtensions N chi => Z a) hx
        _=_ := smul_apply N chi d X a
    · intro h
      calc
        (tau (Y.val.closureValue h) : ℂ)=
            galois (N.subgroupOf H) theta (D.brauer H) tau hfix Y h :=
          (galois_apply (N.subgroupOf H) theta (D.brauer H) tau hfix Y h).symm
        _=((d.comp e.toMonoidHom) • Y) h :=
          congrArg (fun Z : CharacterExtensions (N.subgroupOf H) theta => Z h) hy
        _=_ := smul_apply (N.subgroupOf H) theta _ Y h
  obtain ⟨P,hP,hfield,_,_⟩ := TrialityOriginalJoinedMatchedR48.same_pair_to_matched
    N H hcover hproper hcentral chi theta X Y (D.brauer A) (D.brauer H) hr
  exact ⟨P,hP,hfield⟩

#check original_coprime_full_quotient_matched
end Feit.TrialityCoprimeFullQuotientMatchedR49
