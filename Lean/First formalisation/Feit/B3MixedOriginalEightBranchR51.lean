import Feit.B3MixedOriginalCarrierMatchedR51
import Feit.B3MixedOriginalCommonPhaseR51
import Feit.B3MixedOriginalLowerCentreR51

/-! Original regular and semisimple mixed branches: the signed induction
constructs the upper extension, and the norm-corrected root-pair carrier
constructs the lower extension, with one common phase and quotient response.
The lower field and its coefficient fixity are derived from the same beta.
No chosen upper extension or desired matched relation is an input. -/

noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.B3MixedOriginalEightBranchR51
open CyclicNormCarrier B3MixedOriginalNormalInductionR51

variable {A : Type} [Group A] [Finite A]

theorem original_eight_branch {I : Type*} [Fintype I]
    (N : Subgroup A) [N.Normal] [IsCyclic (A ⧸ N)] (chi : Irr N)
    (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N)
    (hQ : BrauerRealisationInput (A ⧸ N))
    (hinv : ∀ a : A, ∀ n : N, chi (conjugationAction N a n) = chi n)
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    (hfixed : ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
      Irr.galoisConjugate hN sigma.val chi = chi)
    (h : A) (hgen : ∀ x : A ⧸ N, x ∈ Subgroup.zpowers (QuotientGroup.mk' N h))
    (t : cyclotomicClosureˣ) (ht : ((t : cyclotomicClosure) ^ Nat.card (A ⧸ N) : ℂ) ∈ K)
    (M : I → Subgroup A) (hMN : ∀ i, M i ≤ N)
    (hn : ∀ i, h ∈ Subgroup.normalizer (M i : Set A))
    (hp : ∀ i, h ^ period N h ∈ M i) (beta : ∀ i, M i →* ℂˣ)
    (hbetaInv : ∀ i (m : M i) (hm : h * (m : A) * h⁻¹ ∈ M i),
      beta i ⟨h * (m : A) * h⁻¹, hm⟩ = beta i m)
    (hpower : ∀ i, (Units.map cyclotomicClosure.subtype.toMonoidHom t) ^ period N h =
      beta i ⟨h ^ period N h, hp i⟩)
    (hbetaFix : ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup, ∀ i,
      LinearCharacterGalois.coefficient sigma.val (beta i) = beta i)
    (eps : I → ℤ)
    (hpair : characterInnerProduct (chi : N → ℂ)
      (fun n => ∑ i, (eps i : ℂ) * originalInduced N (M i) (beta i) n) = 1)
    (L : Subgroup A) (hLN : L < N) (h0 : A)
    (hq : QuotientGroup.mk' N h0 = QuotientGroup.mk' N h)
    (hc : h0 ∈ Subgroup.centralizer (L : Set A))
    (hp0 : h0 ^ period N h0 ∈ L) (beta0 : L →* ℂˣ)
    (hpower0 : (Units.map cyclotomicClosure.subtype.toMonoidHom t) ^ period N h0 =
      beta0 ⟨h0 ^ period N h0, hp0⟩)
    (hfield0 : characterField (fun l : L => (beta0 l : ℂ)) = K)
    (z : A) (hz : z ∈ L)
    (hcentral : ∀ c : Subgroup.centralizer (N : Set A), (c : A) = 1 ∨ (c : A) = z)
    (mu : ℂˣ) (hchi : chi ⟨z, hLN.le hz⟩ = (mu : ℂ) * chi 1)
    (hbetaz : beta0 ⟨z, hz⟩ = mu)
    (hH : BrauerRealisationInput (carrier L h0)) :
    ∃ P : CyclotomicMatchedPairData N (carrier L h0) chi.realization (conjugationImage N),
      P.alpha.field = K := by
  obtain ⟨X, hX⟩ := B3MixedOriginalCommonPhaseR51.original_upper_common_phase
    N chi hA hN hQ hinv K hK hfixed h hgen t ht M hMN hn hp beta hbetaInv hpower
    hbetaFix eps hpair
  have hfix0 : ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
      LinearCharacterGalois.coefficient sigma.val beta0 = beta0 := by
    intro sigma
    exact B3MixedOriginalLowerCentreR51.line_fixed_from_original_field beta0 K hK
      hfield0.le sigma
  obtain ⟨P, hPK, _⟩ := B3MixedOriginalCarrierMatchedR51.original_carrier_matched
    N L chi X h h0 hgen hq K hK t ht hLN hc hp0 beta0 hpower0 hfix0 hfield0
    z hz hcentral mu hchi hbetaz hA hH hX
  exact ⟨P, hPK⟩

end Feit.B3MixedOriginalEightBranchR51
