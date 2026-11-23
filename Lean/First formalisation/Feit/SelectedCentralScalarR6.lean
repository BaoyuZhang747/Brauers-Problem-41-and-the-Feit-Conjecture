import Feit.CentralCharacter
import Feit.SourceSelectorSubspaceR2

/-!
A central scalar of the same ambient irreducible character acts by the same
scalar on an actual constituent and its selected isotypic subspace. The
LiesAbove map supplies a nonzero intertwiner, whose injectivity is proved.
No desired character value or additional multiplicity is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Feit.SelectedCentralScalarR6
open Representation SourceSelectorCoverR2 SelectorStabilizerGeometryR2

variable {A B : Type} [Group A] [Finite A] [Group B]
  (q : A →* B) (χ : Irr A) (Ξ : Irr B) (hAbove : Irr.LiesAbove q χ Ξ)

include hAbove in
theorem constituent_scalar (a : A) (z : Subgroup.center B) (hz : q a = z.val) :
    χ.realization.representation a = (Ξ.realization.centralCharacter z : ℂ) •
      (1 : Module.End ℂ (Fin χ.realization.dimension → ℂ)) := by
  let : IsIrreducible χ.realization.representation := χ.realization.irreducible
  obtain ⟨f, hf⟩ := (Irr.liesAbove_iff_nonzero_intertwiner q χ Ξ).mp hAbove
  have hinj := (IsIrreducible.injective_or_eq_zero f).resolve_right hf
  apply LinearMap.ext
  intro v
  apply hinj
  change f (χ.realization.representation a v) = f ((Ξ.realization.centralCharacter z : ℂ) • v)
  calc
    f (χ.realization.representation a v) = Ξ.realization.representation (q a) (f v) :=
      IntertwiningMap.isIntertwining _ _ f a v
    _ = (Ξ.realization.centralCharacter z : ℂ) • f v := by
      rw [hz, Ξ.realization.representation_center]
      rfl
    _ = f ((Ξ.realization.centralCharacter z : ℂ) • v) := (map_smul f _ _).symm

variable (U : Subgroup A) (η : Irr U)
  (hmult : characterInnerProduct (η : U → ℂ)
    (χ.realization.representation.character ∘ U.subtype) = 1)

include hAbove in
theorem beta_central_value (m : originalLower U η) (z : Subgroup.center B)
    (hz : q m.val = z.val) :
    beta χ.realization.representation U η hmult m =
      beta χ.realization.representation U η hmult 1 * (Ξ.realization.centralCharacter z : ℂ) := by
  have hs := constituent_scalar q χ Ξ hAbove m.val z hz
  have hb : betaRepresentation χ.realization.representation U η m =
      (Ξ.realization.centralCharacter z : ℂ) •
        (1 : Module.End ℂ (selectorSpace χ.realization.representation U η)) := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    rw [betaRepresentation_apply_val]
    change χ.realization.representation m.val v.val = (Ξ.realization.centralCharacter z : ℂ) • v.val
    rw [hs]
    rfl
  rw [beta_apply, beta_apply, Representation.char_one]
  change LinearMap.trace ℂ _ (betaRepresentation χ.realization.representation U η m) = _
  rw [hb]
  simp [mul_comm]

include hAbove in
/-- The scalar is the actual ambient value divided by its positive degree. -/
theorem beta_central_ratio (m : originalLower U η) (z : Subgroup.center B)
    (hz : q m.val = z.val) :
    beta χ.realization.representation U η hmult m =
      beta χ.realization.representation U η hmult 1 * (Ξ z.val / (Ξ.degree : ℂ)) := by
  rw [beta_central_value q χ Ξ hAbove U η hmult m z hz,
    Ξ.realization.centralCharacter_coe_eq_character_div_degree]
  rw [Ξ.realization_character]
  rfl

end Feit.SelectedCentralScalarR6
