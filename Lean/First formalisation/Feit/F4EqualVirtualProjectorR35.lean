import Feit.ArbitrarySelectorMatchedR33
import Feit.HarishChandraAverageExtensionR32

/-! Integral virtual projection on the same torus-isotypic subspaces.
The actual stabilizer map retains the original B0 action. Integer values of
the whole alternating trace give the field bound after summing, without
requiring integer values of each cohomological degree or constituent. -/
noncomputable section
open scoped Classical BigOperators
set_option Elab.async false
namespace Feit.F4EqualVirtualProjectorR35
open IsotypicStabilizerTraceR2

variable {H B : Type} [Group H] [Finite H] [Group B] [Finite B]
  (T : Subgroup H) (eta : Irr T) (j : B →* stabilizer T eta)

local instance torusFintype : Fintype T := Fintype.ofFinite T

/-- Integral projection, formed from genuine representations of the same B. -/
def projected : VirtualCharacter H →+ VirtualCharacter B where
  toFun omega := omega.sum fun chi n => n • OrdinaryVirtualExpansionR2.character
    ((representation chi.realization.representation T eta).comp j)
  map_zero' := by simp
  map_add' omega omega' := Finsupp.sum_add_index' (by simp)
    (by intros; exact add_smul _ _ _)

theorem projected_single (chi : Irr H) (n : ℤ) :
    projected T eta j (Finsupp.single chi n) = n • OrdinaryVirtualExpansionR2.character
      ((representation chi.realization.representation T eta).comp j) := by
  change (Finsupp.single chi n).sum (fun psi m => m • OrdinaryVirtualExpansionR2.character
    ((representation psi.realization.representation T eta).comp j)) = _
  exact Finsupp.sum_single_index (by simp)

/-- The formula uses the original total virtual trace, with the inverse right value. -/
theorem character_formula (omega : VirtualCharacter H) (b : B) :
    VirtualCharacter.character (projected T eta j omega) b =
      eta 1 / (Nat.card T : ℂ) * ∑ t : T, eta t⁻¹ *
        VirtualCharacter.character omega (inclusion T eta (j b) * t) := by
  induction omega using Finsupp.induction_linear with
  | zero => simp
  | add omega omega' ih ih' =>
    rw [map_add, VirtualCharacter.character_add, Pi.add_apply, ih, ih']
    simp only [VirtualCharacter.character_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  | single chi n =>
    rw [projected_single, VirtualCharacter.character_zsmul]
    simp only [Pi.smul_apply, zsmul_eq_mul, OrdinaryVirtualExpansionR2.character_values]
    change (n : ℂ) * (representation chi.realization.representation T eta).character (j b) = _
    rw [IsotypicStabilizerTraceR2.character_formula]
    have hc : chi.realization.representation.character = (chi : H → ℂ) := chi.realization_character
    simp only [hc, VirtualCharacter.character_single]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    ring

theorem values_mem_of_integer (omega : VirtualCharacter H)
    (hints : ∀ h, ∃ z : ℤ, VirtualCharacter.character omega h = (z : ℂ))
    (K : IntermediateField ℚ ℂ) (heta : eta.field ≤ K) (b : B) :
    VirtualCharacter.character (projected T eta j omega) b ∈ K := by
  rw [character_formula]
  apply IntermediateField.mul_mem
  · exact IntermediateField.div_mem _ (heta (mem_characterField eta 1))
      (IntermediateField.natCast_mem _ _)
  · apply IntermediateField.sum_mem
    intro t _
    apply IntermediateField.mul_mem _ (heta (mem_characterField eta t⁻¹))
    obtain ⟨z, hz⟩ := hints (inclusion T eta (j b) * t)
    rw [hz]
    exact IntermediateField.intCast_mem _ _

theorem galois_fixed (omega : VirtualCharacter H)
    (hints : ∀ h, ∃ z : ℤ, VirtualCharacter.character omega h = (z : ℂ))
    (K : IntermediateField ℚ ℂ) (heta : eta.field ≤ K)
    (hB : BrauerRealisationInput B)
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfix : FixesFieldInCyclotomicClosure K tau) :
    VirtualCharacter.galois hB tau (projected T eta j omega) = projected T eta j omega := by
  apply VirtualCharacter.galois_eq_self
  intro b
  apply hfix
  rw [VirtualCharacter.closureCharacter_coe]
  exact values_mem_of_integer T eta j omega hints K heta b

/-- The literal geometric restriction identity gives the coefficient pairing.
Degree one is used only to normalize the torus projector, and is explicit. -/
theorem restriction_pairing (omega : VirtualCharacter H) (heta : eta.degree = 1)
    (N : Subgroup B) (R : VirtualCharacter N)
    (htrace : ∀ n : N, (Nat.card T : ℂ)⁻¹ * ∑ t : T, eta t⁻¹ *
      VirtualCharacter.character omega (inclusion T eta (j (n : B)) * t) =
        VirtualCharacter.character R n) (chi : Irr N) :
    characterInnerProduct (chi : N → ℂ)
      (fun n : N => VirtualCharacter.character (projected T eta j omega) (n : B)) =
      (R chi : ℂ) := by
  have heq : (fun n : N => VirtualCharacter.character (projected T eta j omega) (n : B)) =
      VirtualCharacter.character R := by
    funext n
    rw [character_formula, Irr.apply_one, heta, Nat.cast_one, one_div]
    exact htrace n
  rw [heq, VirtualCharacter.coefficient_eq_pairing]

end Feit.F4EqualVirtualProjectorR35
