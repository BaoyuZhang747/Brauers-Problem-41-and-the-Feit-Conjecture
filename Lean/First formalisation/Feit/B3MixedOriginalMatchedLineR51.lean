import Feit.B3MixedOriginalLowerPhaseR51
import Feit.E6ProperLeviFixedModelBridgeR43

/-! The original mixed upper and lower use the same quotient return.
Their scalar equality on the full centralizer follows from the literal
two-element centralizer and the same central character value. The retained
fixed-model theorem then constructs both matrices before all sigma. -/

noncomputable section
set_option Elab.async false
namespace Feit.B3MixedOriginalMatchedLineR51

variable {A : Type} [Group A] [Finite A]

def lowerCharacter (N H : Subgroup A) (Y : H →* ℂˣ) :
    OrdinaryIrreducibleCharacter (N ⊓ H : Subgroup A) :=
  OrdinaryIrreducibleCharacter.ofLinearCharacter
    (Y.comp (Subgroup.inclusion (show N ⊓ H ≤ H from inf_le_right)))

theorem original_matched_from_same_lines
    (N H : Subgroup A) [N.Normal] (chi : Irr N) (X : CharacterExtensions N chi)
    (Y : H →* ℂˣ) (hcover : N ⊔ H = ⊤) (hproper : N ⊓ H < N)
    (z : A) (hzN : z ∈ N) (hzH : z ∈ H)
    (hcentral : ∀ c : Subgroup.centralizer (N : Set A), (c : A) = 1 ∨ (c : A) = z)
    (mu : ℂˣ) (hchi : chi ⟨z, hzN⟩ = (mu : ℂ) * chi 1) (hYz : Y ⟨z, hzH⟩ = mu)
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    (hfield : characterField (fun m : (N ⊓ H : Subgroup A) =>
      (Y (Subgroup.inclusion (show N ⊓ H ≤ H from inf_le_right) m) : ℂ)) = K)
    (hA : BrauerRealisationInput A) (hH : BrauerRealisationInput H)
    (nu : (IntermediateField.restrict hK).fixingSubgroup → (A ⧸ N →* ℂˣ))
    (hX : ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
      Irr.galoisConjugate hA sigma.val X.val = X.val.twist ((nu sigma).comp (QuotientGroup.mk' N)))
    (hY : ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
      LinearCharacterGalois.coefficient sigma.val Y =
        ((nu sigma).comp ((QuotientGroup.mk' N).comp H.subtype)) * Y) :
    ∃ P : CyclotomicMatchedPairData N H chi.realization (conjugationImage N),
      P.alpha.field = K ∧
      (∀ a : A, (P.upper.character a : ℂ) = X.val a) ∧
      (∀ h : H, (P.lower.character h : ℂ) = (Y h : ℂ)) := by
  let alpha := lowerCharacter N H Y
  let Yirr := Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofLinearCharacter Y)
  have halphaChar : alpha.character = (fun m =>
      (Y (Subgroup.inclusion (show N ⊓ H ≤ H from inf_le_right) m) : ℂ)) := by
    funext m
    exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character
      (Y.comp (Subgroup.inclusion (show N ⊓ H ≤ H from inf_le_right))) m
  have hYirr (h : H) : Yirr h = (Y h : ℂ) :=
    OrdinaryIrreducibleCharacter.ofLinearCharacter_character Y h
  have halpha : alpha.field = K := by
    change characterField alpha.character = K
    rw [halphaChar]
    exact hfield
  have hC : Subgroup.centralizer (N : Set A) ≤ H := by
    intro c hc
    rcases hcentral ⟨c, hc⟩ with h | h
    · change c = 1 at h
      rw [h]; exact H.one_mem
    · change c = z at h
      rw [h]; exact hzH
  have hXone : X.val 1 = chi 1 := X.property 1
  have hXnonzero : X.val 1 ≠ 0 := by
    rw [Irr.apply_one]
    exact_mod_cast (Nat.ne_of_gt X.val.degree_pos)
  have hnormalized : ∀ c : Subgroup.centralizer (N : Set A),
      X.val c.val / X.val 1 = Yirr ⟨c.val, hC c.property⟩ / Yirr 1 := by
    intro c
    have hYone : Yirr 1 = 1 := by
      simp only [Yirr, Irr.coe_ofOrdinary, OrdinaryIrreducibleCharacter.ofLinearCharacter_character,
        map_one, Units.val_one]
    rw [hYone, div_one]
    rcases hcentral c with hc | hc
    · have he : (⟨c.val, hC c.property⟩ : H) = 1 := Subtype.ext hc
      rw [he, hYone, hc, div_self hXnonzero]
    · have he : (⟨c.val, hC c.property⟩ : H) = ⟨z, hzH⟩ := Subtype.ext hc
      rw [he, hc, hYirr]
      rw [X.property ⟨z, hzN⟩, hchi, ← hXone, mul_div_cancel_right₀ _ hXnonzero, hYz]
  obtain ⟨P, hP, hPX, hPY⟩ := E6ProperLeviFixedModelBridgeR43.exists_matched_pair
    N H chi.realization alpha X.val Yirr hcover hC hproper
    (fun n => (X.property n).trans (congrFun chi.realization_character n).symm)
    (fun m => (hYirr ⟨m.val, m.property.2⟩).trans (congrFun halphaChar m).symm)
    hnormalized hA hH (by
      intro sigma hfix
      have hf : FixesFieldInCyclotomicClosure K sigma := by rwa [halpha] at hfix
      let sg : (IntermediateField.restrict hK).fixingSubgroup :=
        ⟨sigma, (IntermediateField.mem_fixingSubgroup_iff _ sigma).mpr
          ((fixesFieldInCyclotomicClosure_iff hK sigma).mp hf)⟩
      refine ⟨nu sg, hX sg, ?_⟩
      exact B3MixedOriginalLowerPhaseR51.linear_character_return Y
        ((nu sg).comp ((QuotientGroup.mk' N).comp H.subtype)) hH sigma (hY sg))
  refine ⟨P, ?_, hPX, ?_⟩
  · rw [hP]
    exact halpha
  · intro h
    exact (hPY h).trans (hYirr h)

end Feit.B3MixedOriginalMatchedLineR51
