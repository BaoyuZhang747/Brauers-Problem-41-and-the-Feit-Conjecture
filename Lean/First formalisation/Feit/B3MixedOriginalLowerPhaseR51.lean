import Feit.B3MixedOriginalNormalInductionR51

/-! The lower norm-corrected field lift can differ from the Whittaker
lift inside N. Equality in A/N makes its phase c give exactly the SAME
quotient line, not a separately chosen return. -/

noncomputable section
set_option Elab.async false
namespace Feit.B3MixedOriginalLowerPhaseR51
open CyclicNormCarrier B3MixedOriginalCarrierReturnR50
open B3MixedOriginalNormalInductionR51

variable {A : Type} [Group A] [Finite A]

theorem original_lower_common_phase
    (N M : Subgroup A) [N.Normal] (h h0 : A)
    (hgen : ∀ x : A ⧸ N, x ∈ Subgroup.zpowers (QuotientGroup.mk' N h))
    (hq : QuotientGroup.mk' N h0 = QuotientGroup.mk' N h)
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    (t : cyclotomicClosureˣ) (ht : ((t : cyclotomicClosure) ^ Nat.card (A ⧸ N) : ℂ) ∈ K)
    (hMN : M ≤ N) (hc : h0 ∈ Subgroup.centralizer (M : Set A))
    (hp : h0 ^ period N h0 ∈ M) (beta : M →* ℂˣ)
    (hpower : (Units.map cyclotomicClosure.subtype.toMonoidHom t) ^ period N h0 =
      beta ⟨h0 ^ period N h0, hp⟩)
    (hfix : ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
      LinearCharacterGalois.coefficient sigma.val beta = beta) :
    carrier M h0 ⊓ N = M ∧
    (∀ a : A, ∃ n : N, ∃ y : carrier M h0, a = (n : A) * (y : A)) ∧
    ∃ Y : carrier M h0 →* ℂˣ,
      (∀ m : M, Y (Subgroup.inclusion (le_carrier M h0) m) = beta m) ∧
      Y (generator M h0) = Units.map cyclotomicClosure.subtype.toMonoidHom t ∧
      ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
        LinearCharacterGalois.coefficient sigma.val Y =
          ((CyclotomicKummerCocycle.line hgen K hK t ht sigma).comp
            ((QuotientGroup.mk' N).comp (carrier M h0).subtype)) * Y := by
  have hinv : ∀ m : M, ∀ hm : h0 * (m : A) * h0⁻¹ ∈ M,
      beta ⟨h0 * (m : A) * h0⁻¹, hm⟩ = beta m := by
    intro m hm
    congr 1
    apply Subtype.ext
    change h0 * (m : A) * h0⁻¹ = (m : A)
    rw [← hc m m.property]
    simp only [mul_assoc, mul_inv_cancel, mul_one]
  have hline := exists_original_carrier_returns N M h0 hMN
    (Subgroup.centralizer_le_normalizer _ hc) hp beta t hinv hpower
    (IntermediateField.restrict hK).fixingSubgroup
    (CyclotomicKummerCocycle.line hgen K hK t ht) hfix
    (fun sigma => by rw [hq]; exact CyclotomicKummerCocycle.line_generator hgen K hK t ht sigma)
  refine ⟨hline.1, carrier_cover N M h0 ?_, hline.2⟩
  rw [hq]
  exact top_unique (fun x _ => hgen x)

theorem linear_character_return {G : Type*} [Group G] [Finite G]
    (Y ell : G →* ℂˣ) (hG : BrauerRealisationInput G)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hY : LinearCharacterGalois.coefficient sigma Y = ell * Y) :
    Irr.galoisConjugate hG sigma
      (Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofLinearCharacter Y)) =
        (Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofLinearCharacter Y)).twist ell := by
  have hc (g : G) :
      (Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofLinearCharacter Y)).closureValue g =
        (LinearCharacterGalois.closure Y g : cyclotomicClosure) := by
    apply Subtype.ext
    simp only [Irr.closureValue_coe, Irr.coe_ofOrdinary,
      OrdinaryIrreducibleCharacter.ofLinearCharacter_character, LinearCharacterGalois.closure_coe]
  apply Irr.ext
  intro g
  rw [Irr.galoisConjugate_apply, hc]
  change (LinearCharacterGalois.coefficient sigma Y g : ℂ) = _
  rw [hY]
  simp only [MonoidHom.mul_apply, Units.val_mul, Irr.twist_apply, Irr.coe_ofOrdinary,
    OrdinaryIrreducibleCharacter.ofLinearCharacter_character]

end Feit.B3MixedOriginalLowerPhaseR51
