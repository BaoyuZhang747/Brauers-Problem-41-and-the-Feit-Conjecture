import Feit.ConductorWidthGalois

/-!
# Linear independence of the actual Galois orbit

This supplies the nonvanishing step in conductor-width Lemma 2.1 from ordinary
character orthogonality. It has no external character-theoretic assumptions.
-/

noncomputable section

namespace Feit.ConductorWidthGalois

variable {G I : Type*} [Group G] [Finite G]

/-- Distinct actual irreducible trace functions are linearly independent. -/
theorem irreducible_characters_linearIndependent
    (χ : I → OrdinaryIrreducibleCharacter G)
    (hinj : Function.Injective (fun i => (χ i).character)) :
    LinearIndependent ℂ (fun i => (χ i).character) := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hpair (i j : I) :
      (Nat.card G : ℂ)⁻¹ * ∑ g : G, (χ j).character g * (χ i).character g⁻¹ =
        if j = i then 1 else 0 := by
    letI := (χ j).irreducible
    letI := (χ i).irreducible
    have h := Representation.char_orthonormal (χ j).representation (χ i).representation
    by_cases hji : j = i
    · subst j
      simpa [OrdinaryIrreducibleCharacter.character,
        show Nonempty (Representation.Equiv (χ i).representation
          (χ i).representation) from ⟨.refl _⟩] using h
    · have hn : ¬ Nonempty (Representation.Equiv (χ i).representation (χ j).representation) := by
        rintro ⟨e⟩
        exact hji (hinj (Representation.char_iso e).symm)
      simpa [OrdinaryIrreducibleCharacter.character, hn, hji] using h
  apply linearIndependent_iff'.mpr
  intro s a ha i hi
  have hz := congrArg (fun f : G → ℂ =>
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, f g * (χ i).character g⁻¹) ha
  have hzero : (Nat.card G : ℂ)⁻¹ *
      ∑ g : G, (∑ j ∈ s, a j * (χ j).character g) * (χ i).character g⁻¹ = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero] using hz
  have heq : (∑ j ∈ s, a j *
      ((Nat.card G : ℂ)⁻¹ * ∑ g : G, (χ j).character g * (χ i).character g⁻¹)) = 0 := by
    calc
      _ = (Nat.card G : ℂ)⁻¹ *
          ∑ g : G, (∑ j ∈ s, a j * (χ j).character g) * (χ i).character g⁻¹ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro g hg
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = 0 := hzero
  simpa only [hpair, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', if_pos hi] using heq

/-- The actual field-automorphism orbit required by Lemma 2.1. -/
theorem orbit_linearIndependent (χ : OrdinaryIrreducibleCharacter G) :
    LinearIndependent ℂ (fun σ : χ.field ≃ₐ[ℚ] χ.field =>
      fun g : G => (σ (value χ g) : ℂ)) := by
  have h := irreducible_characters_linearIndependent (conjugate χ) (by
    intro σ τ hστ
    apply orbit_injective χ
    funext g
    simpa only [conjugate_character] using congrFun hστ g)
  change LinearIndependent ℂ (fun σ g => (conjugate χ σ).character g) at h
  simpa only [conjugate_character] using h

end Feit.ConductorWidthGalois
