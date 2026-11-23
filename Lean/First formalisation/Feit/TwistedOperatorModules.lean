import Feit.TwistedAlgebraAction
import Feit.TwistedSimpleModules

/-!
# Actual projective operators as twisted-algebra modules

The module is obtained from the explicit universal algebra homomorphism.
Its submodules are precisely the linear subspaces invariant under all the
given operators. Thus projective irreducibility is proved equivalent to
module simplicity, rather than supplied as a module-identification premise.
-/

noncomputable section
namespace Feit.TwistedGroupAlgebra

open scoped BigOperators
open ProjectiveCochains

variable {P K M : Type*} [Group P] [Fintype P] [DecidableEq P] [Field K]
variable [AddCommGroup M] [Module K M]
variable (f : P → P → Kˣ) (hf : IsTwoCocycle f) (hn : IsNormalized f)
variable (T : P → Module.End K M) (h1 : T 1 = 1)
variable (hT : ∀ x y, T x * T y = (f x y : K) • T (x * y))

/-- The actual projective operator system induces this module action. -/
@[instance_reducible] def operatorModule : Module (algebra f hf hn) M :=
  Module.compHom M (realiseAlgHom f hf hn T h1 hT).toRingHom

theorem operatorModule_isScalarTower :
    letI := operatorModule f hf hn T h1 hT
    IsScalarTower K (algebra f hf hn) M := by
  let := operatorModule f hf hn T h1 hT
  apply IsScalarTower.of_algebraMap_smul
  intro r m
  change realiseAlgHom f hf hn T h1 hT (algebraMap K (algebra f hf hn) r) m = r • m
  rw [AlgHom.commutes]
  rfl

theorem operatorModule_basis_smul (x : P) (m : M) :
    letI := operatorModule f hf hn T h1 hT
    basisElement f hf hn x • m = T x m := by
  change realiseAlgHom f hf hn T h1 hT (basisElement f hf hn x) m = _
  rw [realiseAlgHom_basis]

/-- A literal invariant subspace is closed under every algebra element. -/
def operatorInvariantSubmodule (S : Submodule K M)
    (hS : ∀ x m, m ∈ S → T x m ∈ S) :
    letI := operatorModule f hf hn T h1 hT
    Submodule (algebra f hf hn) M := by
  letI := operatorModule f hf hn T h1 hT
  refine { __ := S.toAddSubmonoid, smul_mem' := ?_ }
  intro a m hm
  obtain ⟨v, rfl⟩ := element_surjective f hf hn a
  change realiseAlgHom f hf hn T h1 hT (element f hf hn v) m ∈ S
  rw [element_eq_sum_basis]
  simp only [map_sum, map_smul, realiseAlgHom_basis, LinearMap.sum_apply,
    LinearMap.smul_apply]
  exact S.sum_mem fun x _ => S.smul_mem _ (hS x m hm)

/-- Simplicity of the actual action is exactly projective irreducibility. -/
theorem operatorModule_isSimple_iff :
    letI := operatorModule f hf hn T h1 hT
    IsSimpleModule (algebra f hf hn) M ↔
      Nontrivial M ∧ ∀ S : Submodule K M,
        (∀ x m, m ∈ S → T x m ∈ S) → S = ⊥ ∨ S = ⊤ := by
  let := operatorModule f hf hn T h1 hT
  let := operatorModule_isScalarTower f hf hn T h1 hT
  constructor
  · intro hs
    let := hs
    refine ⟨IsSimpleModule.nontrivial (algebra f hf hn) M, ?_⟩
    intro S hS
    let B := operatorInvariantSubmodule f hf hn T h1 hT S hS
    rcases eq_bot_or_eq_top B with hb | ht
    · left
      ext m
      change m ∈ B ↔ m = 0
      rw [hb]
      rfl
    · right
      ext m
      change m ∈ B ↔ True
      rw [ht]
      simp
  · rintro ⟨hM, hirr⟩
    let := hM
    apply (isSimpleModule_iff (algebra f hf hn) M).mpr
    constructor
    intro S
    have hh := hirr (S.restrictScalars K) (by
      intro x m hm
      rw [← operatorModule_basis_smul f hf hn T h1 hT]
      exact S.smul_mem _ hm)
    rcases hh with hb | ht
    · left
      ext m
      change m ∈ S.restrictScalars K ↔ m = 0
      rw [hb]
      rfl
    · right
      ext m
      change m ∈ S.restrictScalars K ↔ True
      rw [ht]
      simp

end Feit.TwistedGroupAlgebra
