import Feit.CharacterTypes
import Feit.WreathTensorReturns

/-!
# Scalar twists and determinants of actual ordinary characters

Scalar twisting preserves the lattice of invariant subspaces. Determinants
are independent of the chosen irreducible realization and obey the actual
degree-dependent twisting formula. These are the ordinary-character inputs
for the virtual determinant argument in `exc:virtual-determinant`.
-/

noncomputable section
namespace Feit

section ScalarTwists

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]

/-- A unit-valued scalar twist changes no invariant subspace. -/
def scalarTwistSubrepresentationOrderIso (ℓ : G →* Kˣ) (ρ : Representation K G V) :
    Subrepresentation ρ ≃o Subrepresentation (WreathTensor.scalarTwist ℓ ρ) where
  toFun S :=
    { toSubmodule := S.toSubmodule
      apply_mem_toSubmodule g := by
        intro v hv
        exact S.toSubmodule.smul_mem (ℓ g : K) (S.apply_mem_toSubmodule g hv) }
  invFun S :=
    { toSubmodule := S.toSubmodule
      apply_mem_toSubmodule g := by
        intro v hv
        have h := S.toSubmodule.smul_mem ((ℓ g : K)⁻¹) (S.apply_mem_toSubmodule g hv)
        simpa only [WreathTensor.scalarTwist_apply, smul_smul,
          inv_mul_cancel₀ (Units.ne_zero _), one_smul] using h }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem scalarTwist_irreducible_iff (ℓ : G →* Kˣ) (ρ : Representation K G V) :
    Representation.IsIrreducible (WreathTensor.scalarTwist ℓ ρ) ↔
      Representation.IsIrreducible ρ :=
  (scalarTwistSubrepresentationOrderIso ℓ ρ).isSimpleOrder_iff.symm

end ScalarTwists

namespace OrdinaryIrreducibleCharacter

variable {G : Type*} [Group G]

/-- The literal scalar twist of the retained ordinary realization. -/
def twist (χ : OrdinaryIrreducibleCharacter G) (ℓ : G →* ℂˣ) :
    OrdinaryIrreducibleCharacter G where
  dimension := χ.dimension
  representation := WreathTensor.scalarTwist ℓ χ.representation
  irreducible := (scalarTwist_irreducible_iff ℓ χ.representation).mpr χ.irreducible

@[simp] theorem twist_degree (χ : OrdinaryIrreducibleCharacter G) (ℓ : G →* ℂˣ) :
    (χ.twist ℓ).degree = χ.degree := rfl

@[simp] theorem twist_character (χ : OrdinaryIrreducibleCharacter G) (ℓ : G →* ℂˣ)
    (g : G) : (χ.twist ℓ).character g = (ℓ g : ℂ) * χ.character g := by
  change LinearMap.trace ℂ (Fin χ.dimension → ℂ) ((ℓ g : ℂ) • χ.representation g) = _
  simp [OrdinaryIrreducibleCharacter.character, Representation.character]

/-- Twisting by a line multiplies the determinant by that line to the degree. -/
theorem determinantCharacter_twist (χ : OrdinaryIrreducibleCharacter G) (ℓ : G →* ℂˣ) :
    (χ.twist ℓ).determinantCharacter = ℓ ^ χ.degree * χ.determinantCharacter := by
  ext g
  change LinearMap.det ((ℓ g : ℂ) • χ.representation g) =
    (ℓ g : ℂ) ^ χ.degree * LinearMap.det (χ.representation g)
  simp [OrdinaryIrreducibleCharacter.degree]

/-- Equal irreducible trace functions have equal determinant characters. -/
theorem determinantCharacter_eq_of_character_eq [Finite G]
    (χ ψ : OrdinaryIrreducibleCharacter G) (h : χ.character = ψ.character) :
    χ.determinantCharacter = ψ.determinantCharacter := by
  let : Representation.IsIrreducible χ.representation := χ.irreducible
  let : Representation.IsIrreducible ψ.representation := ψ.irreducible
  obtain ⟨e⟩ := nonempty_representationEquiv_of_character_eq χ.representation ψ.representation h
  ext g
  change LinearMap.det (χ.representation g) = LinearMap.det (ψ.representation g)
  have he : ψ.representation g = e.toLinearEquiv.toLinearMap.comp
      ((χ.representation g).comp e.toLinearEquiv.symm.toLinearMap) := by
    apply LinearMap.ext
    intro v
    change ψ.representation g v = e.toLinearEquiv (χ.representation g (e.toLinearEquiv.symm v))
    calc
      _ = ψ.representation g (e.toLinearEquiv (e.toLinearEquiv.symm v)) :=
        congrArg (ψ.representation g) (e.toLinearEquiv.apply_symm_apply v).symm
      _ = _ := (congrArg (fun f => f (e.toLinearEquiv.symm v))
        (e.toIntertwiningMap.isIntertwining' g)).symm
  rw [he, LinearMap.det_conj]

end OrdinaryIrreducibleCharacter

namespace Irr

variable {G : Type*} [Group G] [Finite G]

/-- The actual unit-valued determinant, independent of the chosen realization. -/
def determinant (χ : Irr G) : G →* ℂˣ := χ.realization.determinantCharacter

theorem determinant_eq_of_realization (χ : Irr G) (ρ : OrdinaryIrreducibleCharacter G)
    (hρ : ρ.character = (χ : G → ℂ)) : χ.determinant = ρ.determinantCharacter :=
  OrdinaryIrreducibleCharacter.determinantCharacter_eq_of_character_eq _ _
    (χ.realization_character.trans hρ.symm)

@[simp] theorem determinant_ofOrdinary (χ : OrdinaryIrreducibleCharacter G) :
    (ofOrdinary χ).determinant = χ.determinantCharacter :=
  determinant_eq_of_realization _ χ rfl

/-- Scalar twisting on actual irreducible trace functions. -/
def twist (χ : Irr G) (ℓ : G →* ℂˣ) : Irr G := ofOrdinary (χ.realization.twist ℓ)

omit [Finite G] in
@[simp] theorem twist_apply (χ : Irr G) (ℓ : G →* ℂˣ) (g : G) :
    χ.twist ℓ g = (ℓ g : ℂ) * χ g := by
  change (χ.realization.twist ℓ).character g = _
  rw [OrdinaryIrreducibleCharacter.twist_character, χ.realization_character]

omit [Finite G] in
@[simp] theorem twist_degree (χ : Irr G) (ℓ : G →* ℂˣ) :
    (χ.twist ℓ).degree = χ.degree := by
  change (ofOrdinary (χ.realization.twist ℓ)).degree = χ.degree
  rw [degree_ofOrdinary, OrdinaryIrreducibleCharacter.twist_degree]
  rfl

omit [Finite G] in
@[simp] theorem twist_one (χ : Irr G) : χ.twist 1 = χ := by
  ext g
  simp

omit [Finite G] in
theorem twist_twist (χ : Irr G) (ℓ t : G →* ℂˣ) :
    (χ.twist ℓ).twist t = χ.twist (ℓ * t) := by
  ext g
  simp [mul_comm, mul_left_comm]

theorem determinant_twist (χ : Irr G) (ℓ : G →* ℂˣ) :
    (χ.twist ℓ).determinant = ℓ ^ χ.degree * χ.determinant := by
  rw [twist, determinant_ofOrdinary, OrdinaryIrreducibleCharacter.determinantCharacter_twist]
  rfl

end Irr
end Feit
