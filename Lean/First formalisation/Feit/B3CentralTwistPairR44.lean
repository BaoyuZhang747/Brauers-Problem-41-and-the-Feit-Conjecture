import Feit.B3RationalPairQuadraticR44

/-! The restriction step of the manuscript's GSpin diagonal-pair argument.
The actual upper character has the precise canonical Galois/central-quotient
twist property. Restriction kills that quotient line, so the SAME pair sum
is rational and each of its distinct constituents has degree at most two.
No rationality or quadraticity conclusion is assumed. The preceding original
semisimple-power conjugacy and canonical Jordan-label applicability must
still establish the displayed twist property for the chosen GSpin character. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.B3CentralTwistPairR44

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    (Theta : Irr A) (chi psi : Irr N)
    (hrestriction : ∀ n : N, Theta (n : A) = chi n + psi n)
    (htwist : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∃ nu : A ⧸ N →* ℂˣ, ∀ a : A,
        (sigma (Theta.closureValue a) : ℂ) =
          (nu (QuotientGroup.mk' N a) : ℂ) * Theta a)

include hrestriction htwist in
theorem rational_pair_sum : ∀ n : N, ∃ r : ℚ, chi n + psi n = (r : ℂ) := by
  let trace : N → ℂ := fun n => Theta (n : A)
  have hf : characterField trace ≤ cyclotomicClosure := by
    apply characterField_le_iff.mpr
    intro n
    simpa only [Irr.closureValue_coe] using (Theta.closureValue (n : A)).property
  have hrat : characterField trace ≤ ⊥ := by
    apply CanonicalExtensionField.characterField_le_of_numberField_fixed
      trace ⊥ bot_le hf
    intro sigma n
    have he : characterInField trace hf n = Theta.closureValue (n : A) := by
      apply Subtype.ext
      exact (Irr.closureValue_coe Theta (n : A)).symm
    rw [he]
    apply Subtype.ext
    obtain ⟨nu, hnu⟩ := htwist sigma.val
    have hquot : QuotientGroup.mk' N (n : A) = 1 := by
      exact (QuotientGroup.eq_one_iff _).mpr n.property
    simpa only [hquot, map_one, Units.val_one, one_mul, Irr.closureValue_coe]
      using hnu (n : A)
  intro n
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp (hrat (mem_characterField trace n))
  refine ⟨r, ?_⟩
  exact (hrestriction n).symm.trans (by simpa [trace] using hr.symm)

include hrestriction htwist in
theorem finrank_le_two (hN : BrauerRealisationInput N) (hne : chi ≠ psi) :
    Module.finrank ℚ chi.field ≤ 2 :=
  B3RationalPairQuadraticR44.finrank_le_two hN chi psi hne
    (rational_pair_sum N Theta chi psi hrestriction htwist)

end Feit.B3CentralTwistPairR44
