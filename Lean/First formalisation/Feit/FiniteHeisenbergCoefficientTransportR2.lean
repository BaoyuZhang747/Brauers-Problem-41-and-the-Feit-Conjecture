import Feit.FiniteHeisenbergDomainTransportR2
import Feit.LinearCharacterGalois

/-!
# Actual coefficient transport of finite Heisenberg characters

The transformed linear character satisfies the same concrete commutator
conditions. Its Heisenberg character is constructed internally and has the
literal Galois-transformed values. Thus this restricted coefficient action
needs no Brauer-realization input. Only the optional comparison with the
existing general `Irr.galoisConjugate` takes that API's published input.
-/

noncomputable section
open scoped Classical commutatorElement

namespace Feit.FiniteHeisenbergCoefficientTransportR2

open FiniteHeisenbergCharacterR2 LinearCharacterGalois
open FiniteHeisenbergDomainTransportR2

variable {U : Type*} [Group U] [Finite U] (N : Subgroup U) [N.Normal]
  (θ : N →* ℂˣ)
  (hinv : ∀ u : U, ∀ n : N, θ (conjugationAction N u n) = θ n)
  (hcomm : ∀ u v : U, ⁅u, v⁆ ∈ N)
  (hradical : ∀ u : U, u ∉ N → ∃ v : U, θ ⟨⁅u, v⁆, hcomm u v⟩ ≠ 1)
  (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)

omit [N.Normal] in
theorem coefficient_value_eq_one_iff (n : N) : coefficient σ θ n = 1 ↔ θ n = 1 := by
  constructor
  · intro h
    have hc : σ (closure θ n : cyclotomicClosure) = 1 := by
      apply Subtype.ext
      simpa only [coefficient_coe, Units.val_one, OneMemClass.coe_one] using congrArg Units.val h
    have hv : (closure θ n : cyclotomicClosure) = 1 :=
      σ.injective (hc.trans (map_one σ).symm)
    apply Units.ext
    simpa only [closure_coe, OneMemClass.coe_one, Units.val_one] using
      congrArg (fun z : cyclotomicClosure => (z : ℂ)) hv
  · intro h
    have hc : (closure θ n : cyclotomicClosure) = 1 := by
      apply Subtype.ext
      simp only [closure_coe, h, Units.val_one, OneMemClass.coe_one]
    apply Units.ext
    simp only [coefficient_coe, hc, map_one, OneMemClass.coe_one, Units.val_one]

include hinv in
theorem coefficient_invariant (u : U) (n : N) :
    coefficient σ θ (conjugationAction N u n) = coefficient σ θ n := by
  have hc : (closure θ (conjugationAction N u n) : cyclotomicClosure) = closure θ n := by
    apply Subtype.ext
    simp only [closure_coe, hinv]
  apply Units.ext
  simp only [coefficient_coe, hc]

include hradical in
omit [N.Normal] in
theorem coefficient_radical (u : U) (hu : u ∉ N) :
    ∃ v : U, coefficient σ θ ⟨⁅u, v⁆, hcomm u v⟩ ≠ 1 := by
  obtain ⟨v, hv⟩ := hradical u hu
  exact ⟨v, (coefficient_value_eq_one_iff N θ σ _).not.mpr hv⟩

/-- The actual irreducible above the transformed line, constructed using
the generic Heisenberg theorem rather than a general realization premise. -/
def coefficientCharacter : Irr U :=
  character N (coefficient σ θ) (coefficient_invariant N θ hinv σ) hcomm
    (coefficient_radical N θ hcomm hradical σ)

theorem coefficientCharacter_degree :
    (coefficientCharacter N θ hinv hcomm hradical σ).degree =
      (character N θ hinv hcomm hradical).degree := by
  have h₁ := character_degree_sq N (coefficient σ θ)
    (coefficient_invariant N θ hinv σ) hcomm (coefficient_radical N θ hcomm hradical σ)
  have h₂ := character_degree_sq N θ hinv hcomm hradical
  change (coefficientCharacter N θ hinv hcomm hradical σ).degree ^ 2 = N.index at h₁
  nlinarith

theorem closureValue_normal (n : N) :
    (character N θ hinv hcomm hradical).closureValue (n : U) =
      ((character N θ hinv hcomm hradical).degree : cyclotomicClosure) *
        (closure θ n : cyclotomicClosure) := by
  apply Subtype.ext
  have hnat : (((character N θ hinv hcomm hradical).degree : cyclotomicClosure) : ℂ) =
      ((character N θ hinv hcomm hradical).degree : ℂ) := map_natCast cyclotomicClosure.subtype _
  simpa only [Irr.closureValue_coe, IntermediateField.coe_mul, hnat, closure_coe] using
    character_on_normal N θ hinv hcomm hradical n

theorem closureValue_off_normal (u : U) (hu : u ∉ N) :
    (character N θ hinv hcomm hradical).closureValue u = 0 := by
  apply Subtype.ext
  simpa only [Irr.closureValue_coe, ZeroMemClass.coe_zero] using
    character_off_normal N θ hinv hcomm hradical u hu

/-- Literal Galois transport of all values in the same cyclotomic closure. -/
theorem coefficientCharacter_apply (u : U) :
    coefficientCharacter N θ hinv hcomm hradical σ u =
      (σ ((character N θ hinv hcomm hradical).closureValue u) : ℂ) := by
  by_cases hu : u ∈ N
  · have h := character_on_normal N (coefficient σ θ)
      (coefficient_invariant N θ hinv σ) hcomm
      (coefficient_radical N θ hcomm hradical σ) ⟨u, hu⟩
    change coefficientCharacter N θ hinv hcomm hradical σ u =
      ((coefficientCharacter N θ hinv hcomm hradical σ).degree : ℂ) * _ at h
    rw [coefficientCharacter_degree] at h
    rw [h, closureValue_normal N θ hinv hcomm hradical ⟨u, hu⟩]
    have hnat : (((character N θ hinv hcomm hradical).degree : cyclotomicClosure) : ℂ) =
        ((character N θ hinv hcomm hradical).degree : ℂ) := map_natCast cyclotomicClosure.subtype _
    simp only [map_mul, map_natCast, IntermediateField.coe_mul, hnat, coefficient_coe]
  · rw [closureValue_off_normal N θ hinv hcomm hradical u hu, map_zero, ZeroMemClass.coe_zero]
    exact character_off_normal N (coefficient σ θ)
      (coefficient_invariant N θ hinv σ) hcomm
      (coefficient_radical N θ hcomm hradical σ) u hu

/-- Compatibility with the existing general coefficient action. Its
published realization input is confined to this optional adapter. -/
theorem coefficientCharacter_eq_galoisConjugate (h : BrauerRealisationInput U) :
    coefficientCharacter N θ hinv hcomm hradical σ =
      Irr.galoisConjugate h σ (character N θ hinv hcomm hradical) := by
  ext u
  rw [Irr.galoisConjugate_apply]
  exact coefficientCharacter_apply N θ hinv hcomm hradical σ u

/-- Coefficient stabilizers agree exactly for the Heisenberg character and
its genuine linear character. -/
theorem coefficient_fixed_iff :
    coefficientCharacter N θ hinv hcomm hradical σ = character N θ hinv hcomm hradical ↔
      coefficient σ θ = θ := by
  constructor
  · intro he
    apply MonoidHom.ext
    intro n
    apply Units.ext
    have hv := congrArg (fun ψ : Irr U => ψ (n : U)) he
    have h₁ := character_on_normal N (coefficient σ θ)
      (coefficient_invariant N θ hinv σ) hcomm
      (coefficient_radical N θ hcomm hradical σ) n
    change coefficientCharacter N θ hinv hcomm hradical σ (n : U) =
      ((coefficientCharacter N θ hinv hcomm hradical σ).degree : ℂ) * _ at h₁
    rw [coefficientCharacter_degree] at h₁
    rw [h₁, character_on_normal] at hv
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr
      (Irr.degree_pos (character N θ hinv hcomm hradical)).ne') hv
  · intro he
    apply eq_of_liesAbove N θ hinv hcomm hradical
    · have ht := character_liesAbove N (coefficient σ θ)
        (coefficient_invariant N θ hinv σ) hcomm (coefficient_radical N θ hcomm hradical σ)
      change Irr.LiesAbove N.subtype (line N (coefficient σ θ))
        (coefficientCharacter N θ hinv hcomm hradical σ) at ht
      rw [he] at ht
      exact ht
    · exact character_liesAbove N θ hinv hcomm hradical

/-- The exact coefficient fixed-field test, with no automorphism of all
complex numbers and no general Brauer-realization hypothesis. -/
theorem coefficient_fixed_iff_fixes_field :
    coefficientCharacter N θ hinv hcomm hradical σ = character N θ hinv hcomm hradical ↔
      FixesFieldInCyclotomicClosure (characterField (fun n : N => (θ n : ℂ))) σ := by
  rw [← character_field N θ hinv hcomm hradical,
    ← Irr.realization_field, OrdinaryIrreducibleCharacter.fixes_field_iff_fixes_closureCharacter]
  constructor
  · intro he u
    apply Subtype.ext
    have hv := congrArg (fun ψ : Irr U => ψ u) he
    rw [coefficientCharacter_apply] at hv
    simpa only [Irr.closureValue, OrdinaryIrreducibleCharacter.closureCharacter_coe,
      Irr.realization_character] using hv
  · intro he
    ext u
    rw [coefficientCharacter_apply]
    simpa only [Irr.closureValue, OrdinaryIrreducibleCharacter.closureCharacter_coe,
      Irr.realization_character] using congrArg (fun z : cyclotomicClosure => (z : ℂ)) (he u)

/-- A compatible coefficient/domain transformation of the original line
gives the same transformation of the constructed Heisenberg character. -/
theorem coefficient_domain_compatible (a : MulAut U)
    (hN : ∀ u : U, a u ∈ N ↔ u ∈ N)
    (hcompat : coefficient σ θ = domainLine N a hN θ) :
    coefficientCharacter N θ hinv hcomm hradical σ =
      Irr.domainConjugate a (character N θ hinv hcomm hradical) := by
  rw [← domainCharacter_eq N a hN θ hinv hcomm hradical]
  apply eq_of_liesAbove N (domainLine N a hN θ)
    (domainLine_invariant N a hN θ hinv) hcomm (domainLine_radical N a hN θ hcomm hradical)
  · have ht := character_liesAbove N (coefficient σ θ)
      (coefficient_invariant N θ hinv σ) hcomm (coefficient_radical N θ hcomm hradical σ)
    change Irr.LiesAbove N.subtype (line N (coefficient σ θ))
      (coefficientCharacter N θ hinv hcomm hradical σ) at ht
    rw [hcompat] at ht
    exact ht
  · exact character_liesAbove N (domainLine N a hN θ)
      (domainLine_invariant N a hN θ hinv) hcomm (domainLine_radical N a hN θ hcomm hradical)

/-- The transported coefficient character has precisely the transformed
linear character's actual complex value field. -/
theorem coefficientCharacter_field :
    (coefficientCharacter N θ hinv hcomm hradical σ).field =
      characterField (fun n : N => (coefficient σ θ n : ℂ)) :=
  character_field N (coefficient σ θ) (coefficient_invariant N θ hinv σ) hcomm
    (coefficient_radical N θ hcomm hradical σ)

/-- Forward domain transport preserves the exact complex value field. -/
theorem domainCharacter_field (a : MulAut U) (hN : ∀ u : U, a u ∈ N ↔ u ∈ N) :
    (domainCharacter N a hN θ hinv hcomm hradical).field =
      (character N θ hinv hcomm hradical).field := by
  change characterField (domainCharacter N a hN θ hinv hcomm hradical : U → ℂ) = _
  have he : (domainCharacter N a hN θ hinv hcomm hradical : U → ℂ) =
      (character N θ hinv hcomm hradical : U → ℂ) ∘ a :=
    funext (domainCharacter_apply N a hN θ hinv hcomm hradical)
  rw [he]
  exact characterField_comp_eq_of_surjective _ a a.surjective

end Feit.FiniteHeisenbergCoefficientTransportR2
