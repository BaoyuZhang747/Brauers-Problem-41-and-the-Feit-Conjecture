import Feit.ArbitraryGradedSelectorR52
import Feit.IrrGaloisActions

/-!
# Same-pair projector separation for the original odd-D character

This is the original EFR10/QOF field argument, before the retained graded
selector constructs a matched pair.  Packet covariance, finite-subgroup
separation, scalar values and geometry are INTERNAL original obligations,
not cited background inputs.  No reverse field inclusion or matched outcome
is assumed.  All averages use the same U, theta and actual subgroup R.
-/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.OddDOriginalProjectorSeparationR54
open SelectorStabilizerGeometryR2

variable {N : Type} [Group N] [Finite N]

local instance (U : Subgroup N) : Fintype U := Fintype.ofFinite U

/-- The literal weighted projector trace, evaluated in the cyclotomic closure. -/
def projectorValue (U : Subgroup N) (theta : Irr U) (chi : Irr N) (n : N) :
    cyclotomicClosure :=
  (Nat.card U : cyclotomicClosure)⁻¹ *
    ∑ u : U, theta.closureValue u⁻¹ * chi.closureValue (n * u)

/-- Coefficient transport of the same average, with theta fixed. -/
theorem projectorValue_galois (U : Subgroup N) (theta : Irr U) (chi : Irr N)
    (hN : BrauerRealisationInput N)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (htheta : ∀ u, sigma (theta.closureValue u) = theta.closureValue u) (n : N) :
    projectorValue U theta (Irr.galoisConjugate hN sigma chi) n =
      sigma (projectorValue U theta chi n) := by
  simp only [projectorValue, map_mul, map_inv₀, map_natCast, map_sum,
    Irr.closureValue_galoisConjugate, htheta]

variable (U : Subgroup N) (theta : Irr U) (chi : Irr N)
  (beta : Irr (originalLower U theta))
  (hN : BrauerRealisationInput N)
  (hthetaField : theta.field ≤ beta.field)
  (hformula : ∀ r : originalLower U theta,
    beta.closureValue r = projectorValue U theta chi r.val)
  {C : Type} (anchor : C → cyclotomicClosure) (atAnchor : C → originalLower U theta)
  (hscalar : ∀ c, beta.closureValue (atAnchor c) = (beta.degree : cyclotomicClosure) * anchor c)
  (packet : Set (Irr N))
  (hpacket : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
    (∀ u, sigma (theta.closureValue u) = theta.closureValue u) →
    (∀ c, sigma (anchor c) = anchor c) → Irr.galoisConjugate hN sigma chi ∈ packet)
  (B : Subgroup (originalLower U theta))
  (hseparate : ∀ psi ∈ packet,
    (∀ b : B, projectorValue U theta psi b.val.val =
      projectorValue U theta chi b.val.val) → psi = chi)

include hthetaField hformula hscalar hpacket hseparate in
/-- The full lower character determines the original constituent at this same
pair. Only finite-subgroup values are used for the final separation. -/
theorem original_fixed_of_beta_fixed
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hbeta : FixesFieldInCyclotomicClosure beta.field sigma) :
    Irr.galoisConjugate hN sigma chi = chi := by
  have hb : ∀ r, sigma (beta.closureValue r) = beta.closureValue r :=
    (beta.realization.fixes_field_iff_fixes_closureCharacter sigma).mp
      (by simpa only [Irr.realization_field] using hbeta)
  have ht : ∀ u, sigma (theta.closureValue u) = theta.closureValue u :=
    (theta.realization.fixes_field_iff_fixes_closureCharacter sigma).mp
      (fun x hx => hbeta x (hthetaField (by simpa only [Irr.realization_field] using hx)))
  have ha : ∀ c, sigma (anchor c) = anchor c := by
    intro c
    apply mul_left_cancel₀ (show (beta.degree : cyclotomicClosure) ≠ 0 from
      Nat.cast_ne_zero.mpr beta.degree_pos.ne')
    calc
      (beta.degree : cyclotomicClosure) * sigma (anchor c) =
          sigma (beta.closureValue (atAnchor c)) := by
        rw [hscalar, map_mul, map_natCast]
      _ = beta.closureValue (atAnchor c) := hb _
      _ = (beta.degree : cyclotomicClosure) * anchor c := hscalar c
  apply hseparate _ (hpacket sigma ht ha)
  intro b
  rw [projectorValue_galois U theta chi hN sigma ht, ← hformula, hb]

include hthetaField hformula hscalar hpacket hseparate in
/-- Reverse field inclusion is proved from the original packet and same-pair
separation; it is not an input to this composition. -/
theorem original_field_le : chi.field ≤ beta.field := by
  have hj : beta.realization.field = beta.realization.field ⊔ chi.realization.field := by
    apply OrdinaryIrreducibleCharacter.field_compositum_of_relative_fixedness
      chi.realization beta.realization beta.realization le_rfl
    intro sigma hsigma
    have hb := (beta.realization.fixes_field_iff_fixes_closureCharacter sigma).mp hsigma
    have he := original_fixed_of_beta_fixed U theta chi beta hN hthetaField hformula
      anchor atAnchor hscalar packet hpacket B hseparate sigma
      (by simpa only [Irr.realization_field] using hsigma)
    have hc := (chi.realization.fixes_field_iff_fixes_closureCharacter sigma).mp
      (by simpa only [Irr.realization_field] using
        ((Irr.galoisConjugate_eq_self_iff hN sigma chi).mp he))
    exact ⟨fun _ => hb, fun _ => hc⟩
  simpa only [Irr.realization_field] using
    (show chi.realization.field ≤ beta.realization.field from le_sup_right.trans hj.ge)

section Graded
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (R : Representation ℂ N V)
  [Representation.IsIrreducible (SourceSelectorCoverR2.betaRepresentation R U theta)]
  (hchi : ∀ n, R.character n = chi n) (hdegree : theta.degree = 1)

include hchi hdegree in
/-- The average above is exactly the actual whole-isotypic character, with no
multiplicity-one premise on theta in the restriction of chi. -/
theorem graded_closure_formula (r : originalLower U theta) :
    (GradedSelectorCharacterR2.beta R U theta).closureValue r =
      projectorValue U theta chi r.val := by
  have hnat (k : ℕ) : ((k : cyclotomicClosure) : ℂ) = (k : ℂ) :=
    map_natCast cyclotomicClosure.subtype k
  apply Subtype.ext
  simpa only [projectorValue, IntermediateField.coe_mul, IntermediateField.coe_inv,
    IntermediateField.coe_sum, hnat, Irr.closureValue_coe, hchi] using
    GradedSelectorCharacterR2.character_formula R U theta hdegree r

include hchi hdegree in
/-- The genuine whole-projector character inherits the reverse field bound
from same-pair finite-subgroup separation and original packet covariance. -/
theorem graded_field_le
    (anchor : C → cyclotomicClosure) (atAnchor : C → originalLower U theta)
    (hscalar : ∀ c, (GradedSelectorCharacterR2.beta R U theta).closureValue (atAnchor c) =
      ((GradedSelectorCharacterR2.beta R U theta).degree : cyclotomicClosure) * anchor c)
    (packet : Set (Irr N))
    (hpacket : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ u, sigma (theta.closureValue u) = theta.closureValue u) →
      (∀ c, sigma (anchor c) = anchor c) → Irr.galoisConjugate hN sigma chi ∈ packet)
    (B : Subgroup (originalLower U theta))
    (hseparate : ∀ psi ∈ packet,
      (∀ b : B, projectorValue U theta psi b.val.val =
        projectorValue U theta chi b.val.val) → psi = chi) :
    chi.field ≤ (GradedSelectorCharacterR2.beta R U theta).field :=
  original_field_le U theta chi (GradedSelectorCharacterR2.beta R U theta) hN
    (GradedSelectorCharacterR2.beta_field_bounds R U theta hdegree).1
    (graded_closure_formula U theta chi R hchi hdegree)
    anchor atAnchor hscalar packet hpacket B hseparate

end Graded
end Feit.OddDOriginalProjectorSeparationR54
