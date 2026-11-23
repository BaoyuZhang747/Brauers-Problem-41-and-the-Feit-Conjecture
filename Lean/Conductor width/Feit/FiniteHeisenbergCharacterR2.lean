import Feit.FiniteHeisenbergValuesR2

/-!
# The genuine unique finite Heisenberg character

This constructs a character in `Irr U`, rather than supplying a model or
value formula as data. The assumptions are literal invariance, commutator
membership and nondegeneracy. The construction includes characteristic two;
it never chooses an extension of the linear character to an isotropic group.
The geometric staircase application is a separate obligation.
-/

noncomputable section
open scoped Classical commutatorElement

namespace Feit.FiniteHeisenbergCharacterR2

variable {U : Type*} [Group U] [Finite U] (N : Subgroup U) [N.Normal]
  (θ : N →* ℂˣ)
  (hinv : ∀ u : U, ∀ n : N, θ (conjugationAction N u n) = θ n)
  (hcomm : ∀ u v : U, ⁅u, v⁆ ∈ N)
  (hradical : ∀ u : U, u ∉ N → ∃ v : U, θ ⟨⁅u, v⁆, hcomm u v⟩ ≠ 1)

/-- The actual irreducible linear character afforded by `θ`. -/
def line : Irr N := Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofLinearCharacter θ)

omit [Finite U] [N.Normal] in
@[simp] theorem line_apply (n : N) : line N θ n = (θ n : ℂ) :=
  OrdinaryIrreducibleCharacter.ofLinearCharacter_character θ n

omit [N.Normal] in
theorem liesAbove_iff (χ : Irr U) :
    Irr.LiesAbove N.subtype (line N θ) χ ↔
      ∃ f : Representation.IntertwiningMap (linearCharacterRepresentation θ)
        (χ.realization.representation.comp N.subtype), f ≠ 0 :=
  Irr.liesAbove_iff_nonzero_intertwiner_of_realizations N.subtype (line N θ) χ
    (linearCharacterRepresentation θ) χ.realization.representation rfl χ.realization_character

include hinv hradical in
theorem eq_of_liesAbove (χ ψ : Irr U)
    (hχ : Irr.LiesAbove N.subtype (line N θ) χ)
    (hψ : Irr.LiesAbove N.subtype (line N θ) ψ) : χ = ψ := by
  apply Irr.ext
  intro u
  have he := FiniteHeisenbergValuesR2.unique_character N θ hinv hcomm hradical
    χ.realization ((liesAbove_iff N θ χ).mp hχ)
    ψ.realization ((liesAbove_iff N θ ψ).mp hψ)
  simpa only [Irr.realization_character] using congrFun he u

include hinv hradical in
/-- Existence and uniqueness are proved for actual trace functions. -/
theorem exists_unique : ∃! χ : Irr U, Irr.LiesAbove N.subtype (line N θ) χ := by
  obtain ⟨χ, f, hf⟩ := InvariantLinearConstituentR2.exists_above N θ
  have hχ : Irr.LiesAbove N.subtype (line N θ) (Irr.ofOrdinary χ) :=
    (Irr.liesAbove_iff_nonzero_intertwiner_of_realizations N.subtype
      (line N θ) (Irr.ofOrdinary χ) (linearCharacterRepresentation θ)
      χ.representation rfl rfl).mpr ⟨f, hf⟩
  exact ⟨Irr.ofOrdinary χ, hχ,
    fun ψ hψ => eq_of_liesAbove N θ hinv hcomm hradical ψ (Irr.ofOrdinary χ) hψ hχ⟩

/-- The unique irreducible above the prescribed linear character, chosen
from the proved existence theorem. -/
def character : Irr U :=
  Classical.choose (exists_unique N θ hinv hcomm hradical).exists

theorem character_liesAbove :
    Irr.LiesAbove N.subtype (line N θ) (character N θ hinv hcomm hradical) :=
  Classical.choose_spec (exists_unique N θ hinv hcomm hradical).exists

theorem liesAbove_iff_eq (χ : Irr U) :
    Irr.LiesAbove N.subtype (line N θ) χ ↔ χ = character N θ hinv hcomm hradical := by
  constructor
  · intro hχ
    exact eq_of_liesAbove N θ hinv hcomm hradical χ _ hχ
      (character_liesAbove N θ hinv hcomm hradical)
  · rintro rfl
    exact character_liesAbove N θ hinv hcomm hradical

theorem character_on_normal (n : N) :
    character N θ hinv hcomm hradical (n : U) =
      ((character N θ hinv hcomm hradical).degree : ℂ) * (θ n : ℂ) := by
  let χ := character N θ hinv hcomm hradical
  have hχ := (liesAbove_iff N θ χ).mp (character_liesAbove N θ hinv hcomm hradical)
  simpa only [Irr.realization_character, Irr.degree] using
    FiniteHeisenbergValuesR2.normal_value N θ hinv χ.realization hχ n

theorem character_off_normal (u : U) (hu : u ∉ N) :
    character N θ hinv hcomm hradical u = 0 := by
  let χ := character N θ hinv hcomm hradical
  have hχ := (liesAbove_iff N θ χ).mp (character_liesAbove N θ hinv hcomm hradical)
  simpa only [Irr.realization_character] using
    FiniteHeisenbergValuesR2.off_normal N θ hinv hcomm hradical χ.realization hχ u hu

theorem character_degree_sq : (character N θ hinv hcomm hradical).degree ^ 2 = N.index := by
  let χ := character N θ hinv hcomm hradical
  have hχ := (liesAbove_iff N θ χ).mp (character_liesAbove N θ hinv hcomm hradical)
  exact FiniteHeisenbergValuesR2.degree_sq N θ hinv hcomm hradical χ.realization hχ

theorem character_field : (character N θ hinv hcomm hradical).field =
    characterField (fun n : N => (θ n : ℂ)) := by
  let χ := character N θ hinv hcomm hradical
  have hχ := (liesAbove_iff N θ χ).mp (character_liesAbove N θ hinv hcomm hradical)
  simpa only [Irr.realization_field] using
    FiniteHeisenbergValuesR2.field_eq N θ hinv hcomm hradical χ.realization hχ

include hinv hradical in
/-- The complete generic finite Heisenberg theorem. All character conclusions
are constructed from the concrete group and linear-character hypotheses. -/
theorem exists_unique_with_values :
    ∃! χ : Irr U,
      Irr.LiesAbove N.subtype (line N θ) χ ∧
      (∀ n : N, χ (n : U) = (χ.degree : ℂ) * (θ n : ℂ)) ∧
      (∀ u : U, u ∉ N → χ u = 0) ∧
      χ.degree ^ 2 = N.index ∧
      χ.field = characterField (fun n : N => (θ n : ℂ)) := by
  refine ⟨character N θ hinv hcomm hradical, ⟨character_liesAbove N θ hinv hcomm hradical,
    character_on_normal N θ hinv hcomm hradical,
    character_off_normal N θ hinv hcomm hradical,
    character_degree_sq N θ hinv hcomm hradical,
    character_field N θ hinv hcomm hradical⟩, ?_⟩
  intro χ hχ
  exact (liesAbove_iff_eq N θ hinv hcomm hradical χ).mp hχ.1

end Feit.FiniteHeisenbergCharacterR2
