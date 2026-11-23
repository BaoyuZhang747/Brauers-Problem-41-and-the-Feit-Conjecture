import Feit.IsotypicEvaluation
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The canonical multiplicity space of a trivial tensor factor

For a finite-dimensional irreducible complex representation, the canonical
map `u ↦ (v ↦ u ⊗ v)` identifies the first tensor factor with the actual
normal-group intertwiner space. Injectivity is proved by a dual functional;
surjectivity follows from the checked character-inner-product dimension.
-/

noncomputable section

open scoped TensorProduct

namespace Feit

variable {N V M : Type*} [Group N]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M]

/-- A multiplicity vector gives the literal pure-tensor intertwiner. -/
def canonicalMultiplicityIntertwiner (ρ : Representation ℂ N V) (u : M) :
    Representation.IntertwiningMap ρ
      (Representation.tprod (Representation.trivial ℂ N M) ρ) where
  toLinearMap := TensorProduct.mk ℂ M V u
  isIntertwining' n := by
    ext v
    simp [Representation.tprod_apply, Representation.trivial_apply]

@[simp]
theorem canonicalMultiplicityIntertwiner_apply (ρ : Representation ℂ N V)
    (u : M) (v : V) : canonicalMultiplicityIntertwiner ρ u v =
      TensorProduct.tmul ℂ u v := rfl

/-- The canonical linear map into the genuine intertwining space. -/
def canonicalMultiplicityMap (ρ : Representation ℂ N V) :
    M →ₗ[ℂ] Representation.IntertwiningMap ρ
      (Representation.tprod (Representation.trivial ℂ N M) ρ) where
  toFun := canonicalMultiplicityIntertwiner ρ
  map_add' u w := by ext v; simp [TensorProduct.add_tmul]
  map_smul' a u := by ext v; simp [TensorProduct.smul_tmul']

@[simp]
theorem canonicalMultiplicityMap_apply (ρ : Representation ℂ N V) (u : M) (v : V) :
    canonicalMultiplicityMap ρ u v = TensorProduct.tmul ℂ u v := rfl

/-- A nonzero vector in the irreducible factor detects the multiplicity
vector, so the canonical multiplicity map is injective. -/
theorem canonicalMultiplicityMap_injective (ρ : Representation ℂ N V)
    [Representation.IsIrreducible ρ] :
    Function.Injective (canonicalMultiplicityMap (M := M) ρ) := by
  haveI : Nontrivial ρ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ N) ρ.asModule
  haveI : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  intro u w h
  have ht := congrArg (fun f => f v) h
  have hd := congrArg (fun t => TensorProduct.rid ℂ M
    (TensorProduct.map (LinearMap.id : M →ₗ[ℂ] M) φ t)) ht
  simpa [hφ] using hd

variable [Finite N] [FiniteDimensional ℂ V] [FiniteDimensional ℂ M]

/-- The trace of a trivial tensor factor is its dimension times the other
factor's actual trace. -/
theorem character_trivial_tprod (ρ : Representation ℂ N V) :
    (Representation.tprod (Representation.trivial ℂ N M) ρ).character =
      fun n => (Module.finrank ℂ M : ℂ) * ρ.character n := by
  rw [Representation.char_tensor]
  funext n
  change LinearMap.trace ℂ M 1 * ρ.character n = _
  rw [LinearMap.trace_one]

/-- The actual intertwining-space dimension equals the multiplicity-space
dimension, by the homogeneous trace identity. -/
theorem finrank_canonicalMultiplicity (ρ : Representation ℂ N V)
    [Representation.IsIrreducible ρ] :
    Module.finrank ℂ (Representation.IntertwiningMap ρ
      (Representation.tprod (Representation.trivial ℂ N M) ρ)) = Module.finrank ℂ M :=
  finrank_intertwining_of_character_multiple ρ
    (Representation.tprod (Representation.trivial ℂ N M) ρ) (Module.finrank ℂ M)
    (character_trivial_tprod ρ)

/-- The canonical multiplicity map is bijective; no evaluation or
multiplicity equivalence is assumed. -/
theorem canonicalMultiplicityMap_bijective (ρ : Representation ℂ N V)
    [Representation.IsIrreducible ρ] :
    Function.Bijective (canonicalMultiplicityMap (M := M) ρ) := by
  have hi := canonicalMultiplicityMap_injective (M := M) ρ
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (finrank_canonicalMultiplicity (M := M) ρ).symm).mp hi⟩

/-- The canonical, literal identification of multiplicity vectors and normal
intertwiners for the tensor product with a trivial multiplicity factor. -/
def canonicalMultiplicityEquiv (ρ : Representation ℂ N V) [Representation.IsIrreducible ρ] :
    M ≃ₗ[ℂ] Representation.IntertwiningMap ρ
      (Representation.tprod (Representation.trivial ℂ N M) ρ) :=
  LinearEquiv.ofBijective (canonicalMultiplicityMap ρ) (canonicalMultiplicityMap_bijective ρ)

@[simp]
theorem canonicalMultiplicityEquiv_apply (ρ : Representation ℂ N V)
    [Representation.IsIrreducible ρ] (u : M) (v : V) :
    canonicalMultiplicityEquiv ρ u v = TensorProduct.tmul ℂ u v := rfl

end Feit
