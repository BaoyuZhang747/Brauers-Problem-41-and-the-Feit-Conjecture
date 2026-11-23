import Feit.CoinducedScalarExtensionR13
import Feit.RepresentationHomBaseChangeR2
import Mathlib.RepresentationTheory.Invariants

/-! The literal fixed-vector equations and their scalar extension for the
four AC terms. The equivalence respects the same normalizing group action. -/
noncomputable section
open scoped TensorProduct
namespace Feit.C2ACInvariantsR40
attribute [local instance] Classical.propDecidable

variable {K L G I : Type} [Field K] [Field L] [Algebra K L]
  [Group G] [Fintype G] [Fintype I] [DecidableEq I]
  (U : Subgroup G) (X : Representation K G (I → K))

def equations : (I → K) →ₗ[K] ((U × I) → K) where
  toFun v p := X (p.1 : G) v p.2 - v p.2
  map_add' v w := by
    funext p
    simp only [map_add, Pi.add_apply]
    ring
  map_smul' a v := by
    funext p
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem mem_kernel_iff (v : I → K) :
    v ∈ (equations U X).ker ↔ ∀ u : U, X (u : G) v = v := by
  constructor
  · intro h u
    funext i
    exact sub_eq_zero.mp (congrFun h (u, i))
  · intro h
    funext p
    exact sub_eq_zero.mpr (congrFun (h p.1) p.2)

def invariantsKernelEquiv : Representation.invariants (X.comp U.subtype) ≃ₗ[K] (equations U X).ker where
  toFun v := ⟨v.val, (mem_kernel_iff U X v.val).mpr v.property⟩
  invFun v := ⟨v.val, (mem_kernel_iff U X v.val).mp v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem equations_map (v : I → K) :
    equations U (coordinateScalarExtension (algebraMap K L) X)
        (fun i => algebraMap K L (v i)) =
      fun p => algebraMap K L (equations U X v p) := by
  funext p
  change coordinateScalarExtension (algebraMap K L) X (p.1 : G)
      (fun i => algebraMap K L (v i)) p.2 - algebraMap K L (v p.2) = _
  rw [CoinducedScalarExtensionR13.coordinate_apply]
  exact (map_sub (algebraMap K L) (X (p.1 : G) v p.2) (v p.2)).symm

def baseChangeEquiv : L ⊗[K] Representation.invariants (X.comp U.subtype) ≃ₗ[L]
    Representation.invariants ((coordinateScalarExtension (algebraMap K L) X).comp U.subtype) :=
  ((invariantsKernelEquiv U X).baseChange K L _ _).trans
    ((finiteEquationsKernelBaseChangeEquiv (equations U X)
      (equations U (coordinateScalarExtension (algebraMap K L) X))
      (equations_map U X)).trans
      (invariantsKernelEquiv U (coordinateScalarExtension (algebraMap K L) X)).symm)

theorem baseChangeEquiv_tmul (a : L) (v : Representation.invariants (X.comp U.subtype)) :
    (baseChangeEquiv U X (TensorProduct.tmul K a v) : I → L) =
      fun i => a * algebraMap K L (v.val i) := by
  funext i
  simp [baseChangeEquiv, invariantsKernelEquiv, finiteEquationsKernelBaseChangeEquiv,
    kernelEquivOfCommuting, LinearEquiv.baseChange_tmul, LinearEquiv.trans_apply]
  change (TensorProduct.piScalarRight K L L I
    (TensorProduct.tmul K a (v.val))) i = _
  simp [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
    Algebra.smul_def, mul_comm]

variable [U.Normal]

theorem baseChangeEquiv_action (g : G) (t : L ⊗[K] Representation.invariants (X.comp U.subtype)) :
    baseChangeEquiv U X ((X.toInvariants U g).baseChange L t) =
      (coordinateScalarExtension (algebraMap K L) X).toInvariants U g
        (baseChangeEquiv U X t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
      apply Subtype.ext
      rw [LinearMap.baseChange_tmul, baseChangeEquiv_tmul]
      change (fun i => a * algebraMap K L (X g v.val i)) =
        coordinateScalarExtension (algebraMap K L) X g
          (baseChangeEquiv U X (TensorProduct.tmul K a v) : I → L)
      rw [baseChangeEquiv_tmul]
      change a • (fun i => algebraMap K L (X g v.val i)) =
        coordinateScalarExtension (algebraMap K L) X g
          (a • fun i => algebraMap K L (v.val i))
      rw [map_smul, CoinducedScalarExtensionR13.coordinate_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Scalar extension of the same fixed-vector module, including its group action. -/
def scalarExtensionEquiv : Representation.Equiv
    (IntegralReduction.baseChange (k := L) (X.toInvariants U))
    ((coordinateScalarExtension (algebraMap K L) X).toInvariants U) :=
  .mk (baseChangeEquiv U X) (fun g => by
    apply LinearMap.ext
    intro t
    exact baseChangeEquiv_action (L := L) U X g t)

end Feit.C2ACInvariantsR40
