import Feit.OddDOriginalProjectedPacketR55
import Feit.OddDOriginalProjectorSmallFieldR54
import Feit.LinearCharacters

/-! A conditional finite projector-line dependency for the original y=0 caller.
The line is an explicit premise here. The original Taylor total, actual packet
covariance, centre anchor and geometric pair transport are not constructed by
this module. The packet is the literal restriction packet of the SAME rho.
Test the retained projected-packet theorem with the trivial group, then use
only the identity projector value for the retained small-field consumer. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.OddDOriginalProjectorLineR59
open IsotypicStabilizerTraceR2 SelectorStabilizerGeometryR2
open OddDOriginalProjectorSeparationR54

private def unitCharacter : Irr PUnit :=
  Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofLinearCharacter
    (1 : PUnit →* ℂˣ))

private theorem unit_pairing
    {A V : Type} [Group A] [Finite A]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (R : Representation ℂ A V) (U : Subgroup A) (theta : Irr U) :
    characterInnerProduct (unitCharacter : PUnit → ℂ)
      (Representation.character ((representation R U theta).comp
        (1 : PUnit →* stabilizer U theta))) =
      (Module.finrank ℂ (space R U theta) : ℂ) := by
  have he : (unitCharacter : PUnit → ℂ) = fun _ => 1 := by
    funext x
    change (OrdinaryIrreducibleCharacter.ofLinearCharacter
      (1 : PUnit →* ℂˣ)).character x = 1
    simp
  have hr : Representation.character ((representation R U theta).comp
      (1 : PUnit →* stabilizer U theta)) =
      fun _ => (Module.finrank ℂ (space R U theta) : ℂ) := by
    funext x
    change (representation R U theta).character 1 = _
    exact Representation.char_one _
  rw [he, hr]
  simp [characterInnerProduct]

variable {G N : Type} [Group G] [Group N] [Finite G] [Finite N]

/-- A line in the actual rho projector selects its unique positive restriction
constituent. No multiplicity-free, packet-cardinality or separation premise is
needed for this local statement. -/
theorem exists_unique_projector_line
    (i : N →* G) (rho : Irr G) (U : Subgroup N) (theta : Irr U)
    (hline : Module.finrank ℂ
      (space (rho.realization.representation.comp i) U theta) = 1) :
    ∃ xi : Irr N, Irr.LiesAbove i xi rho ∧
      Module.finrank ℂ (space xi.realization.representation U theta) = 1 ∧
      ∀ psi : Irr N, Irr.LiesAbove i psi rho →
        0 < Module.finrank ℂ (space psi.realization.representation U theta) →
        psi = xi := by
  have ht : characterInnerProduct (unitCharacter : PUnit → ℂ)
      (Representation.character
        ((representation (rho.realization.representation.comp i) U theta).comp
          (1 : PUnit →* stabilizer U theta))) = 1 := by
    rw [unit_pairing, hline, Nat.cast_one]
  obtain ⟨xi, hxi, hweight, huniq⟩ :=
    OddDOriginalProjectedPacketR55.exists_unique_projected_packet
      i rho U theta (1 : PUnit →* stabilizer U theta) unitCharacter ht
  have hdim : Module.finrank ℂ (space xi.realization.representation U theta) = 1 := by
    rw [unit_pairing] at hweight
    exact_mod_cast hweight
  refine ⟨xi, ?_, hdim, ?_⟩
  · change characterInnerProduct (xi : N → ℂ) ((rho : G → ℂ) ∘ i) ≠ 0
    rw [hxi]
    exact one_ne_zero
  · intro psi hpsi hpos
    apply huniq psi hpsi
    rw [unit_pairing]
    exact Nat.cast_ne_zero.mpr hpos.ne'

private theorem projectorValue_one_eq_finrank
    (U : Subgroup N) (theta : Irr U) (hdegree : theta.degree = 1) (xi : Irr N) :
    (projectorValue U theta xi 1 : ℂ) =
      (Module.finrank ℂ (space xi.realization.representation U theta) : ℂ) := by
  letI : Fintype U := Fintype.ofFinite U
  have hn (n : ℕ) : ((n : cyclotomicClosure) : ℂ) = (n : ℂ) :=
    map_natCast cyclotomicClosure.subtype n
  have hchar : xi.realization.representation.character = (xi : N → ℂ) :=
    xi.realization_character
  have ht := IsotypicStabilizerTraceR2.character_formula
    xi.realization.representation U theta (1 : stabilizer U theta)
  have hf : (Module.finrank ℂ (space xi.realization.representation U theta) : ℂ) =
      (Nat.card U : ℂ)⁻¹ * ∑ u : U, theta u⁻¹ * xi (u : N) := by
    simpa only [Representation.char_one, map_one, one_mul, Irr.apply_one,
      hdegree, Nat.cast_one, one_div, hchar] using ht
  simpa only [projectorValue, IntermediateField.coe_mul, IntermediateField.coe_inv,
    IntermediateField.coe_sum, hn, Irr.closureValue_coe, one_mul] using hf.symm

/-- Conditional field control on the SAME restriction packet. The given
constituent's positive projector and rho line derive separation at identity;
packet covariance and the actual anchor remain explicit consumer hypotheses.
An original caller must derive the line from its Taylor theorem and bind those
hypotheses to its actual parameter and centre. -/
theorem original_field_le_of_projector_line
    (i : N →* G) (rho : Irr G) (U : Subgroup N) (theta : Irr U) (chi : Irr N)
    (hchi : Irr.LiesAbove i chi rho) (hdegree : theta.degree = 1)
    (hline : Module.finrank ℂ
      (space (rho.realization.representation.comp i) U theta) = 1)
    (hpositive : 0 < Module.finrank ℂ (space chi.realization.representation U theta))
    (hN : BrauerRealisationInput N) {C : Type} (anchor : C → cyclotomicClosure)
    (hpacket : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ u, sigma (theta.closureValue u) = theta.closureValue u) →
      (∀ c, sigma (anchor c) = anchor c) →
      Irr.LiesAbove i (Irr.galoisConjugate hN sigma chi) rho)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) (hthetaK : theta.field ≤ K)
    (hanchorK : ∀ c, (anchor c : ℂ) ∈ K) : chi.field ≤ K := by
  obtain ⟨xi, _, hxi, huniq⟩ := exists_unique_projector_line i rho U theta hline
  have hchixi : chi = xi := huniq chi hchi hpositive
  have hdimchi : Module.finrank ℂ (space chi.realization.representation U theta) = 1 := by
    rw [hchixi]
    exact hxi
  let packet : Set (Irr N) := {psi | Irr.LiesAbove i psi rho}
  let B : Subgroup (originalLower U theta) := ⊥
  have hseparate : ∀ psi ∈ packet,
      (∀ b : B, projectorValue U theta psi b.val.val =
        projectorValue U theta chi b.val.val) → psi = chi := by
    intro psi hpsi heq
    have hh := congrArg (fun z : cyclotomicClosure => (z : ℂ)) (heq 1)
    change (projectorValue U theta psi 1 : ℂ) =
      (projectorValue U theta chi 1 : ℂ) at hh
    rw [projectorValue_one_eq_finrank U theta hdegree,
      projectorValue_one_eq_finrank U theta hdegree, hdimchi] at hh
    have hdimpsi : Module.finrank ℂ (space psi.realization.representation U theta) = 1 := by
      exact_mod_cast hh
    have hpospsi : 0 < Module.finrank ℂ (space psi.realization.representation U theta) := by
      rw [hdimpsi]
      exact Nat.zero_lt_one
    exact (huniq psi hpsi hpospsi).trans hchixi.symm
  have hvaluesK : ∀ b : B, (projectorValue U theta chi b.val.val : ℂ) ∈ K := by
    intro b
    have hb : b.val = 1 := Subgroup.mem_bot.mp b.property
    have hbN : b.val.val = 1 := congrArg (fun x : originalLower U theta => x.val) hb
    rw [hbN, projectorValue_one_eq_finrank U theta hdegree, hdimchi, Nat.cast_one]
    exact K.one_mem
  exact OddDOriginalProjectorSmallFieldR54.original_field_le_of_finite_values
    U theta chi hN anchor packet hpacket B hseparate K hK hthetaK hanchorK hvaluesK

end Feit.OddDOriginalProjectorLineR59
