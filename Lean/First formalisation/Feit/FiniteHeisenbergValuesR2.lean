import Feit.InvariantLinearConstituentR2
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Finite Heisenberg character values, degree and field

The hypotheses are conjugation invariance of a genuine linear character,
membership of actual commutators in the normal subgroup, and nontriviality
of its commutator pairing against every outside element. Scalar restriction,
vanishing, the square degree and the exact value field are all derived.
There is no odd-prime or linear-character-extension hypothesis.
-/

noncomputable section
open scoped BigOperators Classical commutatorElement

namespace Feit.FiniteHeisenbergValuesR2

open InvariantLinearConstituentR2

variable {U : Type*} [Group U] [Finite U] (N : Subgroup U) [N.Normal]
  (θ : N →* ℂˣ)
  (hinv : ∀ u : U, ∀ n : N, θ (conjugationAction N u n) = θ n)
  (hcomm : ∀ u v : U, ⁅u, v⁆ ∈ N)
  (hradical : ∀ u : U, u ∉ N → ∃ v : U, θ ⟨⁅u, v⁆, hcomm u v⟩ ≠ 1)
  (χ : OrdinaryIrreducibleCharacter U)
  (habove : ∃ f : Representation.IntertwiningMap (linearCharacterRepresentation θ)
    (χ.representation.comp N.subtype), f ≠ 0)

include hinv habove in
omit [Finite U] in
theorem normal_value (n : N) : χ.character (n : U) = (χ.degree : ℂ) * (θ n : ℂ) := by
  let : Representation.IsIrreducible χ.representation := χ.irreducible
  simpa [OrdinaryIrreducibleCharacter.character, OrdinaryIrreducibleCharacter.degree] using
    character_on_normal N θ χ.representation hinv habove n

include hinv habove in
omit [Finite U] in
theorem normal_mul_value (n : N) (u : U) :
    χ.character ((n : U) * u) = (θ n : ℂ) * χ.character u := by
  let : Representation.IsIrreducible χ.representation := χ.irreducible
  change LinearMap.trace ℂ _ (χ.representation ((n : U) * u)) = _
  rw [map_mul, scalar_of_above N θ χ.representation hinv habove n]
  simp [OrdinaryIrreducibleCharacter.character, Representation.character]

include hinv hradical habove in
omit [Finite U] in
/-- A nontrivial commutator value forces the actual ordinary trace to vanish. -/
theorem off_normal (u : U) (hu : u ∉ N) : χ.character u = 0 := by
  obtain ⟨v, hv⟩ := hradical u hu
  let c : N := ⟨⁅u, v⁆, hcomm u v⟩
  have hc : (c : U) * (v * u * v⁻¹) = u := by
    change ⁅u, v⁆ * (v * u * v⁻¹) = u
    simp [commutatorElement_def, mul_assoc]
  have he := normal_mul_value N θ hinv χ habove c (v * u * v⁻¹)
  rw [hc, χ.character_conj] at he
  have hn : (θ c : ℂ) ≠ 1 := fun h => hv (Units.ext h)
  have hz : ((θ c : ℂ) - 1) * χ.character u = 0 := by
    linear_combination -he
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)

include hinv hradical habove in
omit [Finite U] in
/-- The full literal value formula, valid also for even-order groups. -/
theorem value_formula (u : U) :
    χ.character u = if hu : u ∈ N then (χ.degree : ℂ) * (θ ⟨u, hu⟩ : ℂ) else 0 := by
  by_cases hu : u ∈ N
  · rw [dif_pos hu]
    exact normal_value N θ hinv χ habove ⟨u, hu⟩
  · rw [dif_neg hu]
    exact off_normal N θ hinv hcomm hradical χ habove u hu

include hinv hradical habove in
/-- Orthogonality gives the exact square degree, using the actual subgroup index. -/
theorem degree_sq : χ.degree ^ 2 = N.index := by
  let : Fintype U := Fintype.ofFinite U
  let : Fintype N := Fintype.ofFinite N
  let : Invertible (Nat.card U : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let : Representation.IsIrreducible χ.representation := χ.irreducible
  have hself : characterInnerProduct χ.character χ.character = 1 := by
    have h := Representation.char_orthonormal χ.representation χ.representation
    change characterInnerProduct χ.character χ.character = _ at h
    simpa only [if_pos (show Nonempty (χ.representation.Equiv χ.representation)
      from ⟨Representation.Equiv.refl _⟩)] using h
  have ht (u : U) : χ.character u * χ.character u⁻¹ =
      if u ∈ N then (χ.degree : ℂ) ^ 2 else 0 := by
    by_cases hu : u ∈ N
    · rw [if_pos hu]
      have h₁ := normal_value N θ hinv χ habove ⟨u, hu⟩
      have h₂ := normal_value N θ hinv χ habove (⟨u, hu⟩ : N)⁻¹
      change χ.character u⁻¹ = _ at h₂
      rw [h₁, h₂]
      simp only [map_inv, Units.val_inv_eq_inv_val]
      change (χ.degree : ℂ) * (θ ⟨u, hu⟩ : ℂ) *
        ((χ.degree : ℂ) * (θ ⟨u, hu⟩ : ℂ)⁻¹) = _
      calc
        _ = (χ.degree : ℂ) ^ 2 * ((θ ⟨u, hu⟩ : ℂ) * (θ ⟨u, hu⟩ : ℂ)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (θ ⟨u, hu⟩).ne_zero, mul_one]
    · rw [if_neg hu, off_normal N θ hinv hcomm hradical χ habove u hu, zero_mul]
  have hs : (∑ u : U, if u ∈ N then (χ.degree : ℂ) ^ 2 else 0) =
      (Nat.card N : ℂ) * (χ.degree : ℂ) ^ 2 := by
    rw [← Finset.sum_filter]
    rw [Finset.sum_subtype (p := fun u : U => u ∈ N) (F := inferInstance)
      _ (by simp) (fun _ => (χ.degree : ℂ) ^ 2)]
    simp [Nat.card_eq_fintype_card]
  unfold characterInnerProduct at hself
  simp_rw [ht] at hself
  rw [hs] at hself
  have hc : (Nat.card U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hn : (Nat.card N : ℂ) * (χ.degree : ℂ) ^ 2 = (Nat.card U : ℂ) := by
    calc
      _ = (Nat.card U : ℂ) * ((Nat.card U : ℂ)⁻¹ *
          ((Nat.card N : ℂ) * (χ.degree : ℂ) ^ 2)) := by field_simp
      _ = _ := by rw [hself, mul_one]
  have hn' : Nat.card N * χ.degree ^ 2 = Nat.card U := by exact_mod_cast hn
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos : 0 < Nat.card N)
  rw [mul_comm, hn', N.index_mul_card]

include hinv hradical habove in
omit [Finite U] in
/-- Both field inclusions follow from the literal values and the nonzero
integer degree; no rational realization or extension is involved. -/
theorem field_eq : χ.field = characterField (fun n : N => (θ n : ℂ)) := by
  apply le_antisymm
  · apply characterField_le_iff.mpr
    intro u
    rw [value_formula N θ hinv hcomm hradical χ habove u]
    split_ifs with hu
    · exact (characterField _).mul_mem ((characterField _).natCast_mem _)
        (mem_characterField (fun n : N => (θ n : ℂ)) ⟨u, hu⟩)
    · exact (characterField _).zero_mem
  · apply characterField_le_iff.mpr
    intro n
    have hd : (χ.degree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr χ.degree_pos.ne'
    have he : (θ n : ℂ) = χ.character (n : U) / (χ.degree : ℂ) := by
      rw [normal_value N θ hinv χ habove n]
      field_simp
    rw [he]
    exact χ.field.div_mem (mem_characterField χ.character (n : U)) (χ.field.natCast_mem _)

include hinv hradical habove in
/-- Any two actual ordinary irreducibles above the prescribed line have
the same trace. The uniqueness conclusion concerns characters, not models. -/
theorem unique_character (ψ : OrdinaryIrreducibleCharacter U)
    (hψ : ∃ f : Representation.IntertwiningMap (linearCharacterRepresentation θ)
      (ψ.representation.comp N.subtype), f ≠ 0) : χ.character = ψ.character := by
  have hχd := degree_sq N θ hinv hcomm hradical χ habove
  have hψd := degree_sq N θ hinv hcomm hradical ψ hψ
  have hd : χ.degree = ψ.degree := by nlinarith
  funext u
  rw [value_formula N θ hinv hcomm hradical χ habove,
    value_formula N θ hinv hcomm hradical ψ hψ, hd]

end Feit.FiniteHeisenbergValuesR2
