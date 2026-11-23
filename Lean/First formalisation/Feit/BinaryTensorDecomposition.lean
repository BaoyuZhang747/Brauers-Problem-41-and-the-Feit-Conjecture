import Feit.ExternalTensor
import Feit.OrdinaryRealization

/-!
# Actual tensor decomposition for irreducible product-group representations

Choose a simple constituent for the first factor. The second factor acts on
its actual intertwining space. A simple constituent there gives a nonzero
tensor-evaluation intertwiner, which is an equivalence by irreducibility.
Neither a homogeneous restriction nor a tensor decomposition is assumed.
-/

noncomputable section

open scoped TensorProduct

namespace Feit

section MultiplicityAction

variable {G H V W : Type*} [Group G] [Group H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The second factor acts on actual first-factor equivariant maps by
postcomposition with its action on the target. -/
def productMultiplicityAction (ρ : Representation ℂ G V)
    (σ : Representation ℂ (G × H) W) :
    Representation ℂ H (Representation.IntertwiningMap ρ (σ.comp (MonoidHom.inl G H))) where
  toFun h :=
    { toFun := fun f =>
        { toLinearMap := (σ (1, h)).comp f.toLinearMap
          isIntertwining' g := by
            ext v
            change σ (1, h) (f (ρ g v)) = σ (g, 1) (σ (1, h) (f v))
            rw [f.isIntertwining]
            change (σ (1, h) * σ (g, 1)) (f v) = (σ (g, 1) * σ (1, h)) (f v)
            rw [← map_mul, ← map_mul]
            simp }
      map_add' f k := by ext v; exact map_add (σ (1, h)) (f v) (k v)
      map_smul' a f := by ext v; exact map_smul (σ (1, h)) a (f v) }
  map_one' := by
    ext f v
    change σ (1, 1) (f v) = f v
    change σ (1 : G × H) (f v) = f v
    rw [map_one]
    rfl
  map_mul' h k := by
    ext f v
    change σ (1, h * k) (f v) = (σ (1, h) * σ (1, k)) (f v)
    rw [← map_mul]
    simp

@[simp]
theorem productMultiplicityAction_apply (ρ : Representation ℂ G V)
    (σ : Representation ℂ (G × H) W) (h : H)
    (f : Representation.IntertwiningMap ρ (σ.comp (MonoidHom.inl G H))) (v : V) :
    productMultiplicityAction ρ σ h f v = σ (1, h) (f v) := rfl

variable {U : Type*} [AddCommGroup U] [Module ℂ U]

/-- Literal evaluation of a map into the first-factor intertwining space. -/
def productEvaluationLinear (ρ : Representation ℂ G V) (σ : Representation ℂ (G × H) W)
    (τ : Representation ℂ H U)
    (F : Representation.IntertwiningMap τ (productMultiplicityAction ρ σ)) :
    V ⊗[ℂ] U →ₗ[ℂ] W :=
  TensorProduct.lift ((Representation.IntertwiningMap.toLinearMapl
    (ρ := ρ) (σ := σ.comp (MonoidHom.inl G H))).comp F.toLinearMap).flip

@[simp]
theorem productEvaluationLinear_tmul (ρ : Representation ℂ G V)
    (σ : Representation ℂ (G × H) W) (τ : Representation ℂ H U)
    (F : Representation.IntertwiningMap τ (productMultiplicityAction ρ σ)) (v : V) (u : U) :
    productEvaluationLinear ρ σ τ F (v ⊗ₜ[ℂ] u) = F u v := rfl

/-- Tensor evaluation is equivariant for both actual group factors. -/
def productEvaluationIntertwiner (ρ : Representation ℂ G V)
    (σ : Representation ℂ (G × H) W) (τ : Representation ℂ H U)
    (F : Representation.IntertwiningMap τ (productMultiplicityAction ρ σ)) :
    Representation.IntertwiningMap (externalTensor ρ τ) σ where
  toLinearMap := productEvaluationLinear ρ σ τ F
  isIntertwining' gh := by
    rcases gh with ⟨g, h⟩
    ext v u
    change F (τ h u) (ρ g v) = σ (g, h) (F u v)
    rw [F.isIntertwining, productMultiplicityAction_apply, (F u).isIntertwining]
    change (σ (1, h) * σ (g, 1)) (F u v) = σ (g, h) (F u v)
    rw [← map_mul]
    simp

theorem productEvaluationIntertwiner_ne_zero (ρ : Representation ℂ G V)
    (σ : Representation ℂ (G × H) W) (τ : Representation ℂ H U)
    (F : Representation.IntertwiningMap τ (productMultiplicityAction ρ σ)) (hF : F ≠ 0) :
    productEvaluationIntertwiner ρ σ τ F ≠ 0 := by
  intro hzero
  apply hF
  ext u v
  exact congrArg
    (fun A : Representation.IntertwiningMap (externalTensor ρ τ) σ => A (v ⊗ₜ[ℂ] u)) hzero

end MultiplicityAction

section Decomposition

variable {G H W : Type*} [Group G] [Group H] [Finite G] [Finite H]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- Every actual irreducible finite-dimensional complex representation of a
product of two finite groups is equivalent to the external tensor product of
actual coordinate irreducibles of the factors. -/
theorem exists_externalTensor_equiv (σ : Representation ℂ (G × H) W)
    [Representation.IsIrreducible σ] :
    ∃ χ : OrdinaryIrreducibleCharacter G, ∃ ψ : OrdinaryIrreducibleCharacter H,
      Nonempty (Representation.Equiv (externalTensor χ.representation ψ.representation) σ) := by
  let : Nontrivial σ.asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (G × H)) σ.asModule
  let : Nontrivial W := σ.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨χ, f, hf⟩ := exists_ordinary_irreducible_intertwiner (σ.comp (MonoidHom.inl G H))
  let : Representation.IsIrreducible χ.representation := χ.irreducible
  let : Nontrivial (Representation.IntertwiningMap χ.representation
      (σ.comp (MonoidHom.inl G H))) := ⟨⟨f, 0, hf⟩⟩
  obtain ⟨ψ, F, hF⟩ := exists_ordinary_irreducible_intertwiner
    (productMultiplicityAction χ.representation σ)
  let : Representation.IsIrreducible ψ.representation := ψ.irreducible
  let : Representation.IsIrreducible (externalTensor χ.representation ψ.representation) :=
    externalTensor_irreducible χ.representation ψ.representation
  let E := productEvaluationIntertwiner χ.representation σ ψ.representation F
  have hE : E ≠ 0 := productEvaluationIntertwiner_ne_zero
    χ.representation σ ψ.representation F hF
  exact ⟨χ, ψ, ⟨E.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero E).resolve_right hE)⟩⟩

/-- The product decomposition as equality of actual trace functions. -/
theorem exists_external_character_product (σ : Representation ℂ (G × H) W)
    [Representation.IsIrreducible σ] :
    ∃ χ : OrdinaryIrreducibleCharacter G, ∃ ψ : OrdinaryIrreducibleCharacter H,
      σ.character = fun gh => χ.character gh.1 * ψ.character gh.2 := by
  obtain ⟨χ, ψ, ⟨E⟩⟩ := exists_externalTensor_equiv σ
  refine ⟨χ, ψ, ?_⟩
  rw [← Representation.char_iso E, externalTensor_character]
  rfl

end Decomposition

end Feit
