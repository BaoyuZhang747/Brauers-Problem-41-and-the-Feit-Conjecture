import Feit.PrimitiveHomogeneous

/-!
# The full published inertia correspondence as an explicit input

Isaacs, Character Theory of Finite Groups (Academic Press, 1976), Theorem
6.11(b),(d), printed pp.82–83 / PDF pp.95–96, supplies the correspondence
below. Its domain and codomain consist of actual irreducible trace functions
with nonzero actual normal-character pairing. The map is literal finite-sum
induction and preserves that pairing. This input is not proved in this file.

From this precise published input we derive actual ordinary correspondents,
their uniqueness as characters, preservation of natural Hom multiplicities,
and the weaker input used by PrimitiveHomogeneous. No assertion about the
manuscript's primitive descent, source condition, or fields is an input.
-/

noncomputable section
namespace Feit.CliffordInertia

open Feit.PrimitiveHomogeneous

variable {G : Type*} [Group G] [Finite G]
  (N : Subgroup G) [N.Normal] (θ : OrdinaryIrreducibleCharacter N)

/-- The literal normal-group inclusion into its trace-inertia subgroup. -/
def normalInclusion : N →* inertia N θ := Subgroup.inclusion (normal_le_inertia N θ)

/-- Exact published correspondence data on character functions, not on
multiple choices of representations affording the same character. -/
structure Correspondence where
  equiv : IrrAbove (normalInclusion N θ) (Irr.ofOrdinary θ) ≃
    IrrAbove N.subtype (Irr.ofOrdinary θ)
  induced_character : ∀ ψ,
    ((equiv ψ).val : G → ℂ) = inducedCharacterFunction (inertia N θ) (ψ.val : inertia N θ → ℂ)
  multiplicity : ∀ ψ,
    characterInnerProduct θ.character ((ψ.val : inertia N θ → ℂ) ∘ normalInclusion N θ) =
      characterInnerProduct θ.character (((equiv ψ).val : G → ℂ) ∘ N.subtype)

/-- Theorem 6.11(b),(d) is retained as an explicit published input for every
normal subgroup and prescribed actual normal irreducible character. -/
def CliffordInertiaCorrespondenceInput : Prop :=
  ∀ (N : Subgroup G) [N.Normal] (θ : OrdinaryIrreducibleCharacter N),
    Nonempty (Correspondence N θ)

abbrev AboveNormal (χ : OrdinaryIrreducibleCharacter G) : Prop :=
  ∃ f : Representation.IntertwiningMap θ.representation (χ.representation.comp N.subtype), f ≠ 0

abbrev AboveInertia (ψ : OrdinaryIrreducibleCharacter (inertia N θ)) : Prop :=
  ∃ f : Representation.IntertwiningMap θ.representation
    (ψ.representation.comp (normalInclusion N θ)), f ≠ 0

def normalCharacterAbove (χ : OrdinaryIrreducibleCharacter G) (hχ : AboveNormal N θ χ) :
    IrrAbove N.subtype (Irr.ofOrdinary θ) :=
  ⟨Irr.ofOrdinary χ,
    (Irr.liesAbove_iff_nonzero_intertwiner_of_realizations N.subtype
      (Irr.ofOrdinary θ) (Irr.ofOrdinary χ) θ.representation χ.representation rfl rfl).mpr hχ⟩

def inertiaCharacterAbove (ψ : OrdinaryIrreducibleCharacter (inertia N θ))
    (hψ : AboveInertia N θ ψ) : IrrAbove (normalInclusion N θ) (Irr.ofOrdinary θ) :=
  ⟨Irr.ofOrdinary ψ,
    (Irr.liesAbove_iff_nonzero_intertwiner_of_realizations (normalInclusion N θ)
      (Irr.ofOrdinary θ) (Irr.ofOrdinary ψ) θ.representation ψ.representation rfl rfl).mpr hψ⟩

namespace Correspondence

variable (C : Correspondence N θ)

include C

/-- The actual ordinary irreducible afforded by the inverse image of a
prescribed character under the published correspondence. -/
def correspondent (χ : OrdinaryIrreducibleCharacter G) (hχ : AboveNormal N θ χ) :
    OrdinaryIrreducibleCharacter (inertia N θ) :=
  (C.equiv.symm (normalCharacterAbove N θ χ hχ)).val.realization

theorem correspondent_above (χ : OrdinaryIrreducibleCharacter G) (hχ : AboveNormal N θ χ) :
    AboveInertia N θ (C.correspondent N θ χ hχ) := by
  let ψ := C.equiv.symm (normalCharacterAbove N θ χ hχ)
  exact (Irr.liesAbove_iff_nonzero_intertwiner_of_realizations (normalInclusion N θ)
    (Irr.ofOrdinary θ) ψ.val θ.representation ψ.val.realization.representation
    rfl ψ.val.realization_character).mp ψ.property

theorem correspondent_induced (χ : OrdinaryIrreducibleCharacter G) (hχ : AboveNormal N θ χ) :
    χ.character = inducedCharacterFunction (inertia N θ)
      (C.correspondent N θ χ hχ).character := by
  let ψ := C.equiv.symm (normalCharacterAbove N θ χ hχ)
  have hh := C.induced_character ψ
  rw [C.equiv.apply_symm_apply] at hh
  change χ.character = inducedCharacterFunction (inertia N θ) ψ.val.realization.character
  rw [ψ.val.realization_character]
  exact hh

/-- Equality of induced characters determines the inertia correspondent as
an actual trace function. It does not assert equality of matrix realizations. -/
theorem character_eq_of_induced_eq
    (ψ φ : OrdinaryIrreducibleCharacter (inertia N θ))
    (hψ : AboveInertia N θ ψ) (hφ : AboveInertia N θ φ)
    (h : inducedCharacterFunction (inertia N θ) ψ.character =
      inducedCharacterFunction (inertia N θ) φ.character) : ψ.character = φ.character := by
  let p := inertiaCharacterAbove N θ ψ hψ
  let q := inertiaCharacterAbove N θ φ hφ
  have he : C.equiv p = C.equiv q := by
    apply IrrAbove.ext
    intro g
    exact (congrFun (C.induced_character p) g).trans
      ((congrFun h g).trans (congrFun (C.induced_character q) g).symm)
  have hpq := C.equiv.injective he
  exact congrArg (fun x : IrrAbove (normalInclusion N θ) (Irr.ofOrdinary θ) =>
    (x.val : inertia N θ → ℂ)) hpq

/-- The published equality of character pairings becomes equality of the
natural dimensions of the actual normal-group intertwiner spaces. -/
theorem multiplicity_eq_of_induced
    (ψ : OrdinaryIrreducibleCharacter (inertia N θ))
    (χ : OrdinaryIrreducibleCharacter G) (hψ : AboveInertia N θ ψ)
    (hχ : χ.character = inducedCharacterFunction (inertia N θ) ψ.character) :
    Module.finrank ℂ (Representation.IntertwiningMap θ.representation
      (ψ.representation.comp (normalInclusion N θ))) =
    Module.finrank ℂ (Representation.IntertwiningMap θ.representation
      (χ.representation.comp N.subtype)) := by
  let p := inertiaCharacterAbove N θ ψ hψ
  have he : ((C.equiv p).val : G → ℂ) = χ.character :=
    (C.induced_character p).trans hχ.symm
  have hm := C.multiplicity p
  rw [he] at hm
  change characterInnerProduct θ.representation.character
      (Representation.character (ψ.representation.comp (normalInclusion N θ))) =
    characterInnerProduct θ.representation.character
      (Representation.character (χ.representation.comp N.subtype)) at hm
  rw [characterInnerProduct_eq_finrank, characterInnerProduct_eq_finrank] at hm
  exact_mod_cast hm

theorem exists_unique_correspondent (χ : OrdinaryIrreducibleCharacter G)
    (hχ : AboveNormal N θ χ) :
    ∃ ψ : OrdinaryIrreducibleCharacter (inertia N θ), AboveInertia N θ ψ ∧
      χ.character = inducedCharacterFunction (inertia N θ) ψ.character ∧
      (∀ φ : OrdinaryIrreducibleCharacter (inertia N θ), AboveInertia N θ φ →
        χ.character = inducedCharacterFunction (inertia N θ) φ.character →
        φ.character = ψ.character) ∧
      Module.finrank ℂ (Representation.IntertwiningMap θ.representation
        (ψ.representation.comp (normalInclusion N θ))) =
      Module.finrank ℂ (Representation.IntertwiningMap θ.representation
        (χ.representation.comp N.subtype)) := by
  let ψ := C.correspondent N θ χ hχ
  have hψ := C.correspondent_above N θ χ hχ
  have hind := C.correspondent_induced N θ χ hχ
  refine ⟨ψ, hψ, hind, ?_, C.multiplicity_eq_of_induced N θ ψ χ hψ hind⟩
  intro φ hφ hφind
  exact C.character_eq_of_induced_eq N θ φ ψ hφ hψ (hφind.symm.trans hind)

end Correspondence

/-- The full source-shaped correspondence implies the deliberately smaller
surjectivity input used in the proved primitive-homogeneity corollary. -/
theorem CliffordInertiaCorrespondenceInput.toInductionInput
    (h : CliffordInertiaCorrespondenceInput (G := G)) :
    CliffordInertiaInductionInput (G := G) := by
  intro N _ χ θ hχ
  obtain ⟨C⟩ := h N θ
  exact ⟨C.correspondent N θ χ hχ, C.correspondent_induced N θ χ hχ⟩

end Feit.CliffordInertia
