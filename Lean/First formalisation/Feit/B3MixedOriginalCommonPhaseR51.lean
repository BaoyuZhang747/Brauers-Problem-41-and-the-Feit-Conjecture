import Feit.B3MixedOriginalNormalInductionR51

/-! The original mixed signed induction uses one phase c at the common
field lift. Its Kummer quotient line is constructed before any coefficient
automorphism is chosen. Pairing is on the original parabolic lines. -/

noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.B3MixedOriginalCommonPhaseR51
open CyclicNormCarrier B3MixedOriginalCarrierReturnR50
open B3MixedOriginalNormalInductionR51 B3MixedOriginalSignedRestrictionR50

variable {A : Type} [Group A] [Finite A]

theorem original_upper_common_phase {I : Type*} [Fintype I]
    (N : Subgroup A) [N.Normal] [IsCyclic (A ⧸ N)] (theta : Irr N)
    (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N)
    (hQ : BrauerRealisationInput (A ⧸ N))
    (hinv : ∀ a : A, ∀ n : N, theta (conjugationAction N a n) = theta n)
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    (hfixed : ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
      Irr.galoisConjugate hN sigma.val theta = theta)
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
    (hpair : characterInnerProduct (theta : N → ℂ)
      (fun n => ∑ i, (eps i : ℂ) * originalInduced N (M i) (beta i) n) = 1) :
    ∃ X : CharacterExtensions N theta,
      ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
        Irr.galoisConjugate hA sigma.val X.val = X.val.twist
          ((CyclotomicKummerCocycle.line hgen K hK t ht sigma).comp (QuotientGroup.mk' N)) := by
  classical
  let Gamma := (IntermediateField.restrict hK).fixingSubgroup
  let nu : Gamma → (A ⧸ N →* ℂˣ) := CyclotomicKummerCocycle.line hgen K hK t ht
  have hlines : ∀ i, carrier (M i) h ⊓ N = M i ∧
      ∃ Y : carrier (M i) h →* ℂˣ,
        (∀ m : M i, Y (Subgroup.inclusion (le_carrier (M i) h) m) = beta i m) ∧
        Y (generator (M i) h) = Units.map cyclotomicClosure.subtype.toMonoidHom t ∧
        ∀ sigma : Gamma, LinearCharacterGalois.coefficient sigma.val Y =
          ((nu sigma).comp ((QuotientGroup.mk' N).comp (carrier (M i) h).subtype)) * Y := by
    intro i
    exact exists_original_carrier_returns N (M i) h (hMN i) (hn i) (hp i)
      (beta i) t (hbetaInv i) (hpower i) Gamma nu (fun sigma => hbetaFix sigma i)
      (fun sigma => CyclotomicKummerCocycle.line_generator hgen K hK t ht sigma)
  choose Y hYM hYh hY using fun i => (hlines i).2
  have hgenTop : Subgroup.zpowers (QuotientGroup.mk' N h) = ⊤ :=
    top_unique (fun x _ => hgen x)
  have hpairY : characterInnerProduct (theta : N → ℂ)
      (fun n => ∑ i, (eps i : ℂ) * normalInduced N (carrier (M i) h) (Y i) n) = 1 := by
    have hf : (fun n => ∑ i, (eps i : ℂ) * normalInduced N (carrier (M i) h) (Y i) n) =
        (fun n => ∑ i, (eps i : ℂ) * originalInduced N (M i) (beta i) n) := by
      funext n
      apply Finset.sum_congr rfl
      intro i _
      rw [normalInduced_eq_original N (M i) h (hlines i).1 (beta i) (Y i) (hYM i)]
    rw [hf]
    exact hpair
  exact original_upper_from_normal_pairing N theta hA hN hQ hinv Gamma hfixed
    (fun i => carrier (M i) h) Y eps (fun i => carrier_cover N (M i) h hgenTop)
    hpairY nu (fun sigma i => hY i sigma)

end Feit.B3MixedOriginalCommonPhaseR51
