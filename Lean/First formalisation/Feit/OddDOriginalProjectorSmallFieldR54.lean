import Feit.OddDOriginalProjectorSeparationR54
import Feit.UniqueSelectedIrrR2
import Feit.FiniteHeisenbergCharacterR2

/-! The original EFR11 small-field deduction on the SAME projector and finite
subgroup. Literal central values and finite-subgroup values, together with
the original packet/separation argument, control the full character field.
The finite Heisenberg restriction supplies those finite values from its
actual full-centre character. No whole-R field bound is a premise.
All packet/geometry/restriction identifications are internal obligations. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalProjectorSmallFieldR54
open SelectorStabilizerGeometryR2 OddDOriginalProjectorSeparationR54
open scoped commutatorElement

variable {N : Type} [Group N] [Finite N]
  (U : Subgroup N) (theta : Irr U) (chi : Irr N)
  (hN : BrauerRealisationInput N)
  {C : Type} (anchor : C → cyclotomicClosure) (packet : Set (Irr N))
  (hpacket : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
    (∀ u, sigma (theta.closureValue u) = theta.closureValue u) →
    (∀ c, sigma (anchor c) = anchor c) → Irr.galoisConjugate hN sigma chi ∈ packet)
  (B : Subgroup (originalLower U theta))
  (hseparate : ∀ psi ∈ packet,
    (∀ b : B, projectorValue U theta psi b.val.val =
      projectorValue U theta chi b.val.val) → psi = chi)

include hpacket hseparate in
/-- The same original upper character is controlled by finite-subgroup values,
not by a supplied bound on the whole lower character. -/
theorem original_field_le_of_finite_values
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) (hthetaK : theta.field ≤ K)
    (hanchorK : ∀ c, (anchor c : ℂ) ∈ K)
    (hvaluesK : ∀ b : B, (projectorValue U theta chi b.val.val : ℂ) ∈ K) :
    chi.field ≤ K := by
  apply (Irr.field_le_iff_galois_fixed_numberField_r2 hN chi K hK).mpr
  intro sigma
  have hfixed (x : cyclotomicClosure) (hx : (x : ℂ) ∈ K) : sigma.val x = x :=
    (IntermediateField.mem_fixingSubgroup_iff _ sigma.val).mp sigma.property x
      ((IntermediateField.mem_restrict hK x).mpr hx)
  have ht : ∀ u, sigma.val (theta.closureValue u) = theta.closureValue u := by
    intro u
    apply hfixed
    simpa only [Irr.closureValue_coe] using
      hthetaK (mem_characterField (theta : U → ℂ) u)
  have ha : ∀ c, sigma.val (anchor c) = anchor c := fun c => hfixed _ (hanchorK c)
  apply hseparate _ (hpacket sigma.val ht ha)
  intro b
  rw [projectorValue_galois U theta chi hN sigma.val ht]
  exact hfixed _ (hvaluesK b)

section Graded
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (R : Representation ℂ N V)
  [Representation.IsIrreducible (SourceSelectorCoverR2.betaRepresentation R U theta)]
  (hchi : ∀ n, R.character n = chi n) (hdegree : theta.degree = 1)

include hpacket hseparate hchi hdegree in
/-- The retained full-projector upper bound turns finite-value control into a
bound on the actual whole-R character, including its torus values. -/
theorem graded_field_le_of_finite_values
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) (hthetaK : theta.field ≤ K)
    (hanchorK : ∀ c, (anchor c : ℂ) ∈ K)
    (hvaluesK : ∀ b : B, (projectorValue U theta chi b.val.val : ℂ) ∈ K) :
    (GradedSelectorCharacterR2.beta R U theta).field ≤ K := by
  have hc := original_field_le_of_finite_values U theta chi hN anchor packet
    hpacket B hseparate K hK hthetaK hanchorK hvaluesK
  have hchar : characterField R.character = chi.field :=
    congrArg characterField (funext hchi)
  have hb := (GradedSelectorCharacterR2.beta_field_bounds R U theta hdegree).2
  rw [hchar] at hb
  exact hb.trans (sup_le hc hthetaK)
end Graded

variable (Z : Subgroup B) [Z.Normal] (kappa : Z →* ℂˣ)
  (hinv : ∀ b : B, ∀ z : Z, kappa (conjugationAction Z b z) = kappa z)
  (hcomm : ∀ b c : B, ⁅b, c⁆ ∈ Z)
  (hradical : ∀ b : B, b ∉ Z → ∃ c : B, kappa ⟨⁅b, c⁆, hcomm b c⟩ ≠ 1)

/-- The actual finite Heisenberg character needs only its full-centre values
in K. The equality with the same projector restriction remains explicit. -/
theorem projector_values_mem_of_heisenberg_restriction
    (K : IntermediateField ℚ ℂ) (hkappaK : ∀ z, (kappa z : ℂ) ∈ K)
    (hrestriction : ∀ b : B, (projectorValue U theta chi b.val.val : ℂ) =
      FiniteHeisenbergCharacterR2.character Z kappa hinv hcomm hradical b) :
    ∀ b : B, (projectorValue U theta chi b.val.val : ℂ) ∈ K := by
  have hf : (FiniteHeisenbergCharacterR2.character Z kappa hinv hcomm hradical).field ≤ K := by
    rw [FiniteHeisenbergCharacterR2.character_field]
    exact characterField_le_iff.mpr hkappaK
  intro b
  rw [hrestriction]
  exact hf (mem_characterField
    (FiniteHeisenbergCharacterR2.character Z kappa hinv hcomm hradical : B → ℂ) b)

end Feit.OddDOriginalProjectorSmallFieldR54
