import Feit.WreathTensorTrace

/-!
# Irreducibility of actual wreath tensor representations

The normal restriction has the trace of the previously constructed actual
irreducible external tensor product, so character theory supplies an actual
equivalence. Irreducibility on a subgroup then implies irreducibility on the
full acting group.
-/

noncomputable section
namespace Feit.WreathTensor

open scoped TensorProduct

/-- Irreducibility of any restriction implies irreducibility for the full
acting group; surjectivity of the restricting homomorphism is unnecessary. -/
theorem irreducible_of_comp {K G D V : Type*} [Field K] [Group G] [Group D]
    [AddCommGroup V] [Module K V] (R : Representation K G V) (f : D →* G)
    [Representation.IsIrreducible (R.comp f)] : Representation.IsIrreducible R := by
  let T : Representation K D V := R.comp f
  let : Nontrivial T.asModule := IsSimpleModule.nontrivial (MonoidAlgebra K D) T.asModule
  let : Nontrivial V := T.asModuleEquiv.symm.toEquiv.nontrivial
  have hbt : (⊥ : Subrepresentation R) ≠ ⊤ := by
    intro h
    exact bot_ne_top (congrArg Subrepresentation.toSubmodule h)
  let : Nontrivial (Subrepresentation R) := ⟨⟨⊥, ⊤, hbt⟩⟩
  refine ⟨fun S => ?_⟩
  let U : Subrepresentation T :=
    ⟨S.toSubmodule, fun d => S.apply_mem_toSubmodule (f d)⟩
  obtain h | h := eq_bot_or_eq_top U
  · exact Or.inl (Subrepresentation.toSubmodule_injective
      (congrArg (fun X : Subrepresentation T => X.toSubmodule) h))
  · exact Or.inr (Subrepresentation.toSubmodule_injective
      (congrArg (fun X : Subrepresentation T => X.toSubmodule) h))

variable {H A E : Type*} [Group H] [Finite H] [Group A]
  [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

/-- The actual normal-base representation is irreducible for every finite
tensor power, including the empty power. -/
theorem base_irreducible {n : ℕ} (a : A →* Equiv.Perm (Fin n))
    (R : Representation ℂ H E) [Representation.IsIrreducible R] :
    Representation.IsIrreducible
      ((representation a R).comp PermutationWreathProduct.baseEmbedding) := by
  let χ := ordinaryRealization R
  let ψ := finExternalTensor n (fun _ => H) (fun _ => χ)
  let : Representation.IsIrreducible ψ.representation := ψ.irreducible
  let σ : Representation ℂ (Fin n → H) (⨂[ℂ] _i : Fin n, E) :=
    (representation a R).comp PermutationWreathProduct.baseEmbedding
  have hc : ψ.representation.character = σ.character := by
    funext g
    change ψ.character g = (representation a R).character
      (PermutationWreathProduct.baseEmbedding g)
    rw [character_base]
    change (finExternalTensor n (fun _ => H) (fun _ => χ)).character g = _
    rw [finExternalTensor_character]
    simp only [χ, ordinaryRealization_character]
  obtain ⟨e⟩ := nonempty_representationEquiv_of_character_eq_of_irreducible_left
    ψ.representation σ hc
  exact isIrreducible_of_representationEquiv e.symm

/-- The full ordinary wreath tensor representation is irreducible, because
its actual restriction to the base already is. -/
theorem representation_irreducible {n : ℕ} (a : A →* Equiv.Perm (Fin n))
    (R : Representation ℂ H E) [Representation.IsIrreducible R] :
    Representation.IsIrreducible (representation a R) := by
  let := base_irreducible a R
  exact irreducible_of_comp (representation a R) PermutationWreathProduct.baseEmbedding

end Feit.WreathTensor
