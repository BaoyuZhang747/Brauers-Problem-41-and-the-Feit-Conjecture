import Feit.B3MixedOriginalMatchedLineR51

/-! The original lower line is constructed on the norm-corrected carrier.
Its restriction is the original root-pair line, so its exact field, central
value and properness are transported, rather than supplied again as conclusions.
The quotient return is the same Kummer line as for the upper character. -/

noncomputable section
set_option Elab.async false
namespace Feit.B3MixedOriginalCarrierMatchedR51
open CyclicNormCarrier B3MixedOriginalLowerPhaseR51 B3MixedOriginalMatchedLineR51

variable {A : Type} [Group A] [Finite A]

theorem original_carrier_matched
    (N M : Subgroup A) [N.Normal] (chi : Irr N) (X : CharacterExtensions N chi)
    (h h0 : A)
    (hgen : ∀ x : A ⧸ N, x ∈ Subgroup.zpowers (QuotientGroup.mk' N h))
    (hq : QuotientGroup.mk' N h0 = QuotientGroup.mk' N h)
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    (t : cyclotomicClosureˣ) (ht : ((t : cyclotomicClosure) ^ Nat.card (A ⧸ N) : ℂ) ∈ K)
    (hMN : M < N) (hc : h0 ∈ Subgroup.centralizer (M : Set A))
    (hp : h0 ^ period N h0 ∈ M) (beta : M →* ℂˣ)
    (hpower : (Units.map cyclotomicClosure.subtype.toMonoidHom t) ^ period N h0 =
      beta ⟨h0 ^ period N h0, hp⟩)
    (hfix : ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
      LinearCharacterGalois.coefficient sigma.val beta = beta)
    (hbetaField : characterField (fun m : M => (beta m : ℂ)) = K)
    (z : A) (hz : z ∈ M)
    (hcentral : ∀ c : Subgroup.centralizer (N : Set A), (c : A) = 1 ∨ (c : A) = z)
    (mu : ℂˣ) (hchi : chi ⟨z, hMN.le hz⟩ = (mu : ℂ) * chi 1)
    (hbetaz : beta ⟨z, hz⟩ = mu)
    (hA : BrauerRealisationInput A) (hH : BrauerRealisationInput (carrier M h0))
    (hX : ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
      Irr.galoisConjugate hA sigma.val X.val = X.val.twist
        ((CyclotomicKummerCocycle.line hgen K hK t ht sigma).comp (QuotientGroup.mk' N))) :
    ∃ P : CyclotomicMatchedPairData N (carrier M h0) chi.realization (conjugationImage N),
      P.alpha.field = K ∧ (∀ a : A, (P.upper.character a : ℂ) = X.val a) := by
  obtain ⟨hi, hcover, Y, hYM, hYh, hY⟩ := original_lower_common_phase
    N M h h0 hgen hq K hK t ht hMN.le hc hp beta hpower hfix
  have hinter : N ⊓ carrier M h0 = M := (inf_comm _ _).trans hi
  let e : (N ⊓ carrier M h0 : Subgroup A) ≃* M := MulEquiv.subgroupCongr hinter
  have hrestriction : (fun m : (N ⊓ carrier M h0 : Subgroup A) =>
      (Y (Subgroup.inclusion (show N ⊓ carrier M h0 ≤ carrier M h0 from inf_le_right) m) : ℂ)) =
      (fun m : M => (beta m : ℂ)) ∘ e := by
    funext m
    have he : Subgroup.inclusion (show N ⊓ carrier M h0 ≤ carrier M h0 from inf_le_right) m =
        Subgroup.inclusion (le_carrier M h0) (e m) := Subtype.ext rfl
    rw [he, hYM]
    rfl
  have hfield : characterField (fun m : (N ⊓ carrier M h0 : Subgroup A) =>
      (Y (Subgroup.inclusion (show N ⊓ carrier M h0 ≤ carrier M h0 from inf_le_right) m) : ℂ)) = K := by
    rw [hrestriction]
    exact (characterField_comp_eq_of_surjective (fun m : M => (beta m : ℂ)) e e.surjective).trans hbetaField
  have hsup : N ⊔ carrier M h0 = ⊤ := by
    apply top_unique
    intro a _
    obtain ⟨n, y, rfl⟩ := hcover a
    exact (N ⊔ carrier M h0).mul_mem ((show N ≤ N ⊔ carrier M h0 from le_sup_left) n.property)
      ((show carrier M h0 ≤ N ⊔ carrier M h0 from le_sup_right) y.property)
  have hproper : N ⊓ carrier M h0 < N := by rw [hinter]; exact hMN
  have hzH : z ∈ carrier M h0 := le_carrier M h0 hz
  have hYz : Y ⟨z, hzH⟩ = mu := (hYM ⟨z, hz⟩).trans hbetaz
  obtain ⟨P, hPK, hPX, _⟩ := original_matched_from_same_lines
    N (carrier M h0) chi X Y hsup hproper z (hMN.le hz) hzH hcentral mu hchi hYz
    K hK hfield hA hH (CyclotomicKummerCocycle.line hgen K hK t ht) hX hY
  exact ⟨P, hPK, hPX⟩

end Feit.B3MixedOriginalCarrierMatchedR51
