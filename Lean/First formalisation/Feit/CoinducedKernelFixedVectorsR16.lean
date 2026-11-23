import Feit.CoinducedSupportEvaluationR16

/-! Actual double-coset kernels land in fixed-vector spaces when the
conjugate subgroup acts trivially on the inducing representation. The
geometric relation and the absence of fixed vectors remain explicit. -/
noncomputable section
namespace Feit.CoinducedKernelFixedVectorsR16
open Representation CoinducedSupportEvaluationR16

variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] (P : Subgroup G)
  (X : Representation K P V)
  (A : IntertwiningMap (coind P.subtype X) (coind P.subtype X))

theorem kernel_fixed_of_relation (n : G) (p q : P)
    (hrel : (p : G) * n = n * (q : G)) (hq : X q = 1) (v : V) :
    X p (kernel P X A n v) = kernel P X A n v := by
  calc
    _ = kernel P X A ((p : G) * n) v := (kernel_left P X A p n v).symm
    _ = kernel P X A (n * (q : G)) v := congrArg (fun x => kernel P X A x v) hrel
    _ = kernel P X A n (X q v) := kernel_right P X A n q v
    _ = kernel P X A n v := by rw [hq, Module.End.one_apply]

theorem kernel_eq_zero_of_no_fixed (n : G) (H : Subgroup P)
    (hrel : ∀ h : H, ∃ q : P, ((h : P) : G) * n = n * (q : G) ∧ X q = 1)
    (hfixed : ∀ v : V, (∀ h : H, X (h : P) v = v) → v = 0) :
    kernel P X A n = 0 := by
  apply LinearMap.ext
  intro v
  change kernel P X A n v = 0
  apply hfixed
  intro h
  obtain ⟨q, hq, htrivial⟩ := hrel h
  exact kernel_fixed_of_relation P X A n (h : P) q hq htrivial v

end Feit.CoinducedKernelFixedVectorsR16
