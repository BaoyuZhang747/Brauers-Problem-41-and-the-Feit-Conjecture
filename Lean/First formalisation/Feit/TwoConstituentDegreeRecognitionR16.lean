import Feit.TwoConstituentDecompositionR16

/-! Nonzero pairings identify the actual two constituents, so unequal
degrees witnessed by the original Gamma predicate order those same two
characters. No degree inequality for a chosen decomposition is assumed. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.TwoConstituentDegreeRecognitionR16
open Representation

variable {G : Type*} [Group G] [Fintype G]

theorem pairing_zero_of_ne (η χ : Irr G) (hne : η ≠ χ) :
    characterInnerProduct (η : G → ℂ) (χ : G → ℂ) = 0 := by
  letI : IsIrreducible η.realization.representation := η.realization.irreducible
  letI : IsIrreducible χ.realization.representation := χ.realization.irreducible
  letI : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hnone : ¬ Nonempty (Equiv η.realization.representation χ.realization.representation) := by
    rintro ⟨e⟩
    apply hne
    apply Irr.ext
    intro g
    have h := congrFun (char_iso e) g
    change η.realization.character g = χ.realization.character g at h
    simpa only [Irr.realization_character] using h
  have h := char_orthonormal χ.realization.representation η.realization.representation
  rw [card_inv_mul_sum_char_mul_char_eq_finrank] at h
  simp only [if_neg hnone, Nat.cast_zero] at h
  rw [← η.realization_character, ← χ.realization_character]
  exact (characterInnerProduct_eq_finrank η.realization.representation
    χ.realization.representation).trans h

theorem eq_left_or_right_of_pairing (χ ψ η : Irr G)
    (f : G → ℂ) (hf : f = fun g => χ g + ψ g)
    (hη : characterInnerProduct (η : G → ℂ) f ≠ 0) :
    η = χ ∨ η = ψ := by
  by_contra hn
  have hn' := not_or.mp hn
  apply hη
  rw [hf]
  have hs : characterInnerProduct (η : G → ℂ) (fun g => χ g + ψ g) =
      characterInnerProduct (η : G → ℂ) (χ : G → ℂ) +
        characterInnerProduct (η : G → ℂ) (ψ : G → ℂ) := by
    unfold characterInnerProduct
    simp only [add_mul, Finset.sum_add_distrib, mul_add]
  rw [hs, pairing_zero_of_ne η χ hn'.1, pairing_zero_of_ne η ψ hn'.2, add_zero]

theorem exists_ordered_constituents (f : G → ℂ)
    (htwo : ∃ χ ψ : Irr G, χ ≠ ψ ∧ f = fun g => χ g + ψ g)
    (hunequal : ∃ η ζ : Irr G, η.degree ≠ ζ.degree ∧
      characterInnerProduct (η : G → ℂ) f ≠ 0 ∧
      characterInnerProduct (ζ : G → ℂ) f ≠ 0) :
    ∃ χ ψ : Irr G, χ.degree < ψ.degree ∧ f = fun g => χ g + ψ g := by
  obtain ⟨χ, ψ, _, hf⟩ := htwo
  obtain ⟨η, ζ, hdeg, hη, hζ⟩ := hunequal
  have hηmem := eq_left_or_right_of_pairing χ ψ η f hf hη
  have hζmem := eq_left_or_right_of_pairing χ ψ ζ f hf hζ
  have hd : χ.degree ≠ ψ.degree := by
    intro he
    have hηd : η.degree = χ.degree := hηmem.elim
      (congrArg Irr.degree) (fun h => (congrArg Irr.degree h).trans he.symm)
    have hζd : ζ.degree = χ.degree := hζmem.elim
      (congrArg Irr.degree) (fun h => (congrArg Irr.degree h).trans he.symm)
    exact hdeg (hηd.trans hζd.symm)
  rcases lt_or_gt_of_ne hd with hlt | hgt
  · exact ⟨χ, ψ, hlt, hf⟩
  · refine ⟨ψ, χ, hgt, ?_⟩
    simpa only [add_comm] using hf

end Feit.TwoConstituentDegreeRecognitionR16
