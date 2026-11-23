import Feit.IsotypicCharacter

/-!
# Full-group recovery by literal Clifford evaluation

The tensor action is explicitly the constructed multiplicity action tensored
with the given projective extension. Evaluation injectivity proves its ordinary
multiplication law, and evaluation supplies an equivalence with the full group
representation. No tensor representation or evaluation equivalence is assumed.
-/

noncomputable section

open scoped TensorProduct

namespace Feit.CliffordHom.Extension

variable {G V W : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {N : Subgroup G} [N.Normal] {ρ : Representation ℂ N V}
  (P : CliffordHom.Extension N ρ) (σ : Representation ℂ G W)
  [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ]
  (hAbove : ∃ f : Representation.IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0)

/-- The actual full-group ordinary tensor action on the Clifford multiplicity
space and the normal irreducible space. -/
def tensorRepresentation
    (hAbove : ∃ f : Representation.IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0) :
    Representation ℂ G
    (Representation.IntertwiningMap ρ (σ.comp N.subtype) ⊗[ℂ] V) where
  toFun g := TensorProduct.map (P.action σ g) (P.projective g).toLinearMap
  map_one' := by
    apply LinearMap.ext
    intro t
    apply (P.evaluation_bijective σ hAbove).injective
    rw [P.evaluation_tensor_equivariant]
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro t
    apply (P.evaluation_bijective σ hAbove).injective
    change isotypicEvaluation ρ (σ.comp N.subtype)
        (TensorProduct.map (P.action σ (g * h)) (P.projective (g * h)).toLinearMap t) =
      isotypicEvaluation ρ (σ.comp N.subtype)
        (TensorProduct.map (P.action σ g) (P.projective g).toLinearMap
          (TensorProduct.map (P.action σ h) (P.projective h).toLinearMap t))
    rw [P.evaluation_tensor_equivariant, P.evaluation_tensor_equivariant,
      P.evaluation_tensor_equivariant, map_mul]
    rfl

@[simp]
theorem tensorRepresentation_apply (g : G)
    (t : Representation.IntertwiningMap ρ (σ.comp N.subtype) ⊗[ℂ] V) :
    P.tensorRepresentation σ hAbove g t =
      TensorProduct.map (P.action σ g) (P.projective g).toLinearMap t := rfl

@[simp]
theorem tensorRepresentation_tmul (g : G)
    (f : Representation.IntertwiningMap ρ (σ.comp N.subtype)) (v : V) :
    P.tensorRepresentation σ hAbove g (TensorProduct.tmul ℂ f v) =
      TensorProduct.tmul ℂ (P.action σ g f) (P.projective g v) := rfl

/-- Literal evaluation is an intertwiner for the full group. -/
def tensorEvaluationIntertwiner : Representation.IntertwiningMap
    (P.tensorRepresentation σ hAbove) σ where
  toLinearMap := isotypicEvaluation ρ (σ.comp N.subtype)
  isIntertwining' g := by
    apply LinearMap.ext
    intro t
    exact P.evaluation_tensor_equivariant σ g t

/-- Evaluation recovers the full ordinary representation as an actual
equivariant linear equivalence. -/
def tensorEvaluationEquiv : Representation.Equiv (P.tensorRepresentation σ hAbove) σ :=
  (P.tensorEvaluationIntertwiner σ hAbove).ofBijective (P.evaluation_bijective σ hAbove)

@[simp]
theorem tensorEvaluationEquiv_tmul
    (f : Representation.IntertwiningMap ρ (σ.comp N.subtype)) (v : V) :
    P.tensorEvaluationEquiv σ hAbove (TensorProduct.tmul ℂ f v) = f v := rfl

/-- The recovered full tensor representation has exactly the original trace. -/
theorem tensorRepresentation_character :
    (P.tensorRepresentation σ hAbove).character = σ.character :=
  Representation.char_iso (P.tensorEvaluationEquiv σ hAbove)

/-- The recovered tensor representation is irreducible as a full-group
ordinary representation. -/
theorem tensorRepresentation_isIrreducible :
    Representation.IsIrreducible (P.tensorRepresentation σ hAbove) := by
  apply (Representation.irreducible_iff_isSimpleModule_asModule _).mpr
  let E := LinearEquiv.ofBijective
    (Representation.IntertwiningMap.equivLinearMapAsModule
      (P.tensorRepresentation σ hAbove) σ (P.tensorEvaluationIntertwiner σ hAbove))
    (P.evaluation_bijective σ hAbove)
  exact IsSimpleModule.congr E

end Feit.CliffordHom.Extension
