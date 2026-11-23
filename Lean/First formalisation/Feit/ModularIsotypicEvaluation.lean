import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Literal isotypic evaluation over an algebraically closed field

The argument uses an actual module decomposition into copies and Schur's
lemma. It uses no ordinary-character inner product and no characteristic
restriction. Such a decomposition is derived in the Clifford application.
-/

noncomputable section
namespace Feit.ModularIsotypicEvaluation

open scoped TensorProduct BigOperators

variable {K G V W : Type*} [Field K] [Monoid G]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable (ρ : Representation K G V) (σ : Representation K G W)

def evaluation : Representation.IntertwiningMap ρ σ ⊗[K] V →ₗ[K] W :=
  TensorProduct.lift (Representation.IntertwiningMap.toLinearMapl (ρ := ρ) (σ := σ))

@[simp] theorem evaluation_tmul (f : Representation.IntertwiningMap ρ σ) (v : V) :
    evaluation ρ σ (f ⊗ₜ[K] v) = f v := rfl

variable (n : ℕ) (E : σ.asModule ≃ₗ[MonoidAlgebra K G] (Fin n → ρ.asModule))

/-- Actual copies of the target identify its Hom space with copies of the
source endomorphism space. -/
def homCopiesEquiv : Representation.IntertwiningMap ρ σ ≃ₗ[K]
    (Fin n → Representation.IntertwiningMap ρ ρ) where
  toFun f i := (Representation.IntertwiningMap.equivLinearMapAsModule ρ ρ).symm
    ((LinearMap.proj i).comp (E.toLinearMap.comp
      (Representation.IntertwiningMap.equivLinearMapAsModule ρ σ f)))
  invFun u := (Representation.IntertwiningMap.equivLinearMapAsModule ρ σ).symm
    (E.symm.toLinearMap.comp (LinearMap.pi fun i =>
      Representation.IntertwiningMap.equivLinearMapAsModule ρ ρ (u i)))
  left_inv f := by
    ext v
    change E.symm (E (f v)) = f v
    exact E.symm_apply_apply _
  right_inv u := by
    funext i
    ext v
    exact congrArg (fun z : Fin n → ρ.asModule => ρ.asModuleEquiv (z i))
      (E.apply_symm_apply (fun j => ρ.asModuleEquiv.symm (u j v)))
  map_add' f g := by
    funext i
    ext v
    exact congrArg (fun z : Fin n → ρ.asModule => ρ.asModuleEquiv (z i))
      (E.map_add (σ.asModuleEquiv.symm (f v)) (σ.asModuleEquiv.symm (g v)))
  map_smul' a f := by
    funext i
    ext v
    exact congrArg (fun z : Fin n → ρ.asModule => ρ.asModuleEquiv (z i))
      (E.map_smul_of_tower a (σ.asModuleEquiv.symm (f v)))

include E in
theorem finrank_hom_of_copies [IsAlgClosed K] [FiniteDimensional K V]
    [Representation.IsIrreducible ρ] :
    Module.finrank K (Representation.IntertwiningMap ρ σ) = n := by
  rw [(homCopiesEquiv ρ σ n E).finrank_eq, Module.finrank_pi_fintype]
  simp

include E in
theorem evaluation_surjective_of_copies : Function.Surjective (evaluation ρ σ) := by
  classical
  let f (i : Fin n) : Representation.IntertwiningMap ρ σ :=
    (Representation.IntertwiningMap.equivLinearMapAsModule ρ σ).symm
      (E.symm.toLinearMap.comp (LinearMap.single (MonoidAlgebra K G)
        (fun _ : Fin n => ρ.asModule) i))
  have hf (i : Fin n) (v : V) : f i v =
      σ.asModuleEquiv (E.symm (Pi.single i (ρ.asModuleEquiv.symm v))) := rfl
  intro w
  let u : Fin n → ρ.asModule := E (σ.asModuleEquiv.symm w)
  refine ⟨∑ i : Fin n, TensorProduct.tmul K (f i) (ρ.asModuleEquiv (u i)), ?_⟩
  simp only [map_sum, evaluation_tmul, hf, LinearEquiv.symm_apply_apply]
  rw [← map_sum, ← map_sum, LinearMap.sum_single_apply]
  simpa only [u, LinearEquiv.symm_apply_apply] using σ.asModuleEquiv.apply_symm_apply w

include E in
theorem evaluation_bijective_of_copies [IsAlgClosed K]
    [FiniteDimensional K V] [FiniteDimensional K W]
    [Representation.IsIrreducible ρ] : Function.Bijective (evaluation ρ σ) := by
  have hsurj := evaluation_surjective_of_copies ρ σ n E
  have hdim : Module.finrank K (Representation.IntertwiningMap ρ σ ⊗[K] V) =
      Module.finrank K W := by
    rw [Module.finrank_tensorProduct, finrank_hom_of_copies ρ σ n E]
    have h := (E.restrictScalars K).finrank_eq
    rw [σ.asModuleEquiv.finrank_eq, Module.finrank_pi_fintype] at h
    simpa [ρ.asModuleEquiv.finrank_eq] using h.symm
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj, hsurj⟩

end Feit.ModularIsotypicEvaluation
