import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! The actual scalar extension of an algebra module, and scalar descent for
endomorphisms. This constructs the action on the literal tensor product. -/

noncomputable section
open scoped TensorProduct
namespace Feit.AlgebraModuleScalarExtensionR2

variable (k K A V : Type*) [Field k] [Field K] [Algebra k K]
  [Ring A] [Algebra k A] [AddCommGroup V] [Module k V] [Module A V]
  [IsScalarTower k A V]

/-- The extension of the original action, not an independently chosen action. -/
def extensionAction : K ⊗[k] A →ₐ[K] Module.End K (K ⊗[k] V) :=
  AlgHom.liftEquiv k K A (Module.End K (K ⊗[k] V))
    ((Module.End.baseChangeHom k K V).comp (Algebra.lsmul k k V))

@[instance_reducible] def extensionModule : Module (K ⊗[k] A) (K ⊗[k] V) :=
  Module.compHom (K ⊗[k] V) (extensionAction k K A V).toRingHom

attribute [local instance] extensionModule

@[simp] theorem extension_smul_tmul (s t : K) (a : A) (v : V) :
    (s ⊗ₜ[k] a) • (t ⊗ₜ[k] v) = (s * t) ⊗ₜ[k] (a • v) := by
  change (extensionAction k K A V (s ⊗ₜ[k] a)) (t ⊗ₜ[k] v) = _
  change s • (((Algebra.lsmul k k V) a).baseChange K (t ⊗ₜ[k] v)) = _
  rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul']
  rfl

instance extensionTower : IsScalarTower K (K ⊗[k] A) (K ⊗[k] V) where
  smul_assoc s a v := by
    change extensionAction k K A V (s • a) v = s • extensionAction k K A V a v
    rw [map_smul]
    rfl

instance extensionComm : SMulCommClass (K ⊗[k] A) K (K ⊗[k] V) where
  smul_comm a c x := by
    change extensionAction k K A V a (c • x) = c • extensionAction k K A V a x
    exact (extensionAction k K A V a).map_smul c x

/-- Every original module endomorphism extends to the canonical module. -/
def extendEnd (f : Module.End A V) :
    Module.End (K ⊗[k] A) (K ⊗[k] V) where
  toFun := (f.restrictScalars k).baseChange K
  map_add' := map_add _
  map_smul' a x := by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul s a =>
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul t v => simp [extension_smul_tmul, LinearMap.baseChange_tmul]
      | add x y hx hy => simp_all [smul_add]
    | add a b ha hb => simp_all [add_smul]

@[simp] theorem extendEnd_tmul (f : Module.End A V) (s : K) (v : V) :
    extendEnd k K A V f (s ⊗ₜ[k] v) = s ⊗ₜ[k] f v := rfl

end Feit.AlgebraModuleScalarExtensionR2
