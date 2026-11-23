import Feit.InducedRepresentation
import Feit.OrdinaryRealization
import Mathlib.Algebra.Module.ULift

/-!
# The arbitrary-character and irreducible-inducer primitive conventions agree

The source definition at `parts/elementary.tex:53–54` and
`parts/introduction.tex:17–18` excludes induction from any ordinary character.
An actual subrepresentation injects into coinduction as the equivariant
functions valued in that subrepresentation. Evaluation at one detects it.
Thus irreducible induction forces an irreducible inducing representation.
This proves the equivalence of conventions without a new convention hypothesis.
-/

noncomputable section
namespace Feit

universe v

section Coinduction

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (H : Subgroup G) (ρ : Representation K H V)

/-- An equivariant function supported on the subgroup, with prescribed value at one. -/
def coindSupportedSection (v : V) : Representation.coindV H.subtype ρ := by
  classical
  refine ⟨fun x => if hx : x ∈ H then ρ ⟨x, hx⟩ v else 0, ?_⟩
  intro h x
  change (if hx : (h : G) * x ∈ H then ρ ⟨(h : G) * x, hx⟩ v else 0) =
    ρ h (if hx : x ∈ H then ρ ⟨x, hx⟩ v else 0)
  by_cases hx : x ∈ H
  · have hhx : (h : G) * x ∈ H := H.mul_mem h.property hx
    simp only [dif_pos hx, dif_pos hhx]
    change ρ (h * (⟨x, hx⟩ : H)) v = ρ h (ρ ⟨x, hx⟩ v)
    rw [map_mul, Module.End.mul_apply]
  · have hhx : (h : G) * x ∉ H := by
      intro hc
      have := H.mul_mem (H.inv_mem h.property) hc
      simp only [inv_mul_cancel_left] at this
      exact hx this
    simp only [dif_neg hx, dif_neg hhx, map_zero]

@[simp] theorem coindSupportedSection_one (v : V) :
    (coindSupportedSection H ρ v).val 1 = v := by
  classical
  change (if hx : (1 : G) ∈ H then ρ ⟨1, hx⟩ v else 0) = v
  rw [dif_pos H.one_mem]
  change ρ (1 : H) v = v
  simp

/-- The genuine subrepresentation of equivariant functions valued in `S`. -/
def coindSubrepresentation (S : Subrepresentation ρ) :
    Subrepresentation (Representation.coind H.subtype ρ) where
  toSubmodule :=
    { carrier := {f | ∀ g, f.val g ∈ S}
      zero_mem' := fun _ => S.toSubmodule.zero_mem
      add_mem' := fun hf hk g => S.toSubmodule.add_mem (hf g) (hk g)
      smul_mem' := fun c _ hf g => S.toSubmodule.smul_mem c (hf g) }
  apply_mem_toSubmodule g _f hf x := hf (x * g)

/-- Evaluation at one detects membership in the original subrepresentation. -/
theorem coindSupportedSection_mem (S : Subrepresentation ρ) (v : V) :
    coindSupportedSection H ρ v ∈ coindSubrepresentation H ρ S ↔ v ∈ S := by
  classical
  constructor
  · intro hv
    simpa using hv 1
  · intro hv x
    change (if hx : x ∈ H then ρ ⟨x, hx⟩ v else 0) ∈ S
    split_ifs with hx
    · exact S.apply_mem_toSubmodule ⟨x, hx⟩ hv
    · exact S.toSubmodule.zero_mem

theorem coindSubrepresentation_injective :
    Function.Injective (coindSubrepresentation H ρ) := by
  intro S T h
  ext v
  change v ∈ S ↔ v ∈ T
  rw [← coindSupportedSection_mem H ρ S v, ← coindSupportedSection_mem H ρ T v, h]

@[simp] theorem coindSubrepresentation_bot :
    coindSubrepresentation H ρ ⊥ = ⊥ := by
  ext f
  change (∀ g, f.val g = 0) ↔ f = 0
  constructor
  · intro hf
    apply Subtype.ext
    funext g
    exact hf g
  · rintro rfl g
    rfl

@[simp] theorem coindSubrepresentation_top :
    coindSubrepresentation H ρ ⊤ = ⊤ := by
  ext f
  change (∀ g, f.val g ∈ (⊤ : Submodule K V)) ↔
    f ∈ (⊤ : Submodule K (Representation.coindV H.subtype ρ))
  simp

/-- Irreducibility of actual coinduction forces irreducibility of the original
representation. This argument needs no finiteness or semisimplicity assumption. -/
theorem irreducible_of_coind_irreducible
    [Representation.IsIrreducible (Representation.coind H.subtype ρ)] :
    Representation.IsIrreducible ρ := by
  have hbt : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
    intro he
    have hh := congrArg (coindSubrepresentation H ρ) he
    rw [coindSubrepresentation_bot, coindSubrepresentation_top] at hh
    exact bot_ne_top hh
  let : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, hbt⟩⟩
  refine ⟨fun S => ?_⟩
  rcases eq_bot_or_eq_top (coindSubrepresentation H ρ S) with hs | hs
  · left
    apply coindSubrepresentation_injective H ρ
    simpa only [coindSubrepresentation_bot] using hs
  · right
    apply coindSubrepresentation_injective H ρ
    simpa only [coindSubrepresentation_top] using hs

end Coinduction

section OrdinaryInduction

variable {G V : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [Finite G] in
/-- Every finite-dimensional ordinary character has a literal finite-coordinate
realization, including reducible and zero representations. -/
theorem exists_finiteCoordinate_character (H : Subgroup G)
    (ρ : Representation ℂ H V) :
    ∃ d : ℕ, ∃ R : Representation ℂ H (Fin d → ℂ), R.character = ρ.character :=
  ⟨Module.finrank ℂ V, coordinateRepresentation ρ,
    (Representation.char_iso (coordinateRepresentationEquiv ρ)).symm⟩

/-- If the actual induced character is irreducible, its inducing representation
is irreducible; no irreducibility assumption on that inducer is supplied. -/
theorem inducing_irreducible_of_character_eq (H : Subgroup G)
    (ρ : Representation ℂ H V) (χ : OrdinaryIrreducibleCharacter G)
    (hχ : χ.character = inducedCharacterFunction H ρ.character) :
    Representation.IsIrreducible ρ := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Representation.IsIrreducible χ.representation := χ.irreducible
  obtain ⟨e⟩ := nonempty_representationEquiv_of_character_eq_of_irreducible_left
    χ.representation (Representation.coind H.subtype ρ)
    (hχ.trans (coind_character_eq_inducedCharacterFunction H ρ).symm)
  let : Representation.IsIrreducible (Representation.coind H.subtype ρ) :=
    isIrreducible_of_representationEquiv e.symm
  exact irreducible_of_coind_irreducible H ρ

/-- Every actual character inducing an irreducible character is itself the
character of an ordinary irreducible, on a finite coordinate space. -/
theorem exists_irreducible_inducer (H : Subgroup G)
    (ρ : Representation ℂ H V) (χ : OrdinaryIrreducibleCharacter G)
    (hχ : χ.character = inducedCharacterFunction H ρ.character) :
    ∃ ψ : OrdinaryIrreducibleCharacter H,
      ψ.character = ρ.character ∧ χ.character = inducedCharacterFunction H ψ.character := by
  let : Representation.IsIrreducible ρ := inducing_irreducible_of_character_eq H ρ χ hχ
  exact ⟨ordinaryRealization ρ, ordinaryRealization_character ρ,
    by rw [ordinaryRealization_character]; exact hχ⟩

end OrdinaryInduction

namespace OrdinaryIrreducibleCharacter

variable {G : Type*} [Group G] [Finite G]

/-- The manuscript's arbitrary ordinary-character convention, expressed using
actual finite-dimensional complex representations, including reducible ones. -/
def IsPrimitiveFromCharacters (χ : OrdinaryIrreducibleCharacter G) : Prop :=
  ¬ ∃ H : Subgroup G, H ≠ ⊤ ∧ ∃ d : ℕ,
    ∃ ρ : Representation ℂ H (Fin d → ℂ),
      χ.character = inducedCharacterFunction H ρ.character

/-- The existing irreducible-inducer convention agrees with the full ordinary-
character convention; arbitrary inducing representations are allowed. -/
theorem isPrimitive_iff_fromCharacters (χ : OrdinaryIrreducibleCharacter G) :
    χ.IsPrimitive ↔ χ.IsPrimitiveFromCharacters := by
  constructor
  · intro hp ⟨H, hH, d, ρ, hρ⟩
    obtain ⟨ψ, _, hψ⟩ := exists_irreducible_inducer H ρ χ hρ
    exact hp ⟨H, hH, ψ, hψ⟩
  · intro hp ⟨H, hH, ψ, hψ⟩
    exact hp ⟨H, hH, ψ.dimension, ψ.representation, hψ⟩

/-- The same primitive predicate excludes induction from any finite-dimensional
complex carrier, not only a preselected coordinate model. -/
theorem IsPrimitive.not_induced_from_representation {χ : OrdinaryIrreducibleCharacter G}
    (hp : χ.IsPrimitive) (H : Subgroup G) (hH : H ≠ ⊤)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) :
    χ.character ≠ inducedCharacterFunction H ρ.character := by
  intro hρ
  obtain ⟨ψ, _, hψ⟩ := exists_irreducible_inducer H ρ χ hρ
  exact hp ⟨H, hH, ψ, hψ⟩

/-- The equivalence also quantifies directly over arbitrary finite-dimensional
complex carriers, in every universe. No irreducibility or nonzero condition is
placed on the proposed inducing representation. -/
theorem isPrimitive_iff_no_representation_induction (χ : OrdinaryIrreducibleCharacter G) :
    χ.IsPrimitive ↔ ∀ (H : Subgroup G), H ≠ ⊤ →
      ∀ (V : Type v) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ H V),
        χ.character ≠ inducedCharacterFunction H ρ.character := by
  constructor
  · intro hp H hH V _ _ _ ρ
    exact hp.not_induced_from_representation H hH ρ
  · intro hp ⟨H, hH, ψ, hψ⟩
    let E : (Fin ψ.dimension → ℂ) ≃ₗ[ℂ] ULift.{v} (Fin ψ.dimension → ℂ) :=
      ULift.moduleEquiv.symm
    let ρ : Representation ℂ H (ULift.{v} (Fin ψ.dimension → ℂ)) :=
      (E.conjAlgEquiv ℂ).toMonoidHom.comp ψ.representation
    have hc : ρ.character = ψ.character := by
      funext h
      exact LinearMap.trace_conj' (ψ.representation h) E
    apply hp H hH (ULift.{v} (Fin ψ.dimension → ℂ)) ρ
    rw [hc]
    exact hψ

end OrdinaryIrreducibleCharacter
end Feit
