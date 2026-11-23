import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.OrderOfElement

/-! A four-term semilinear trace spans the original vector space by fixed
vectors. Dedekind independence replaces division by four, so characteristic
two is included. The selected basis is on the same original carrier. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.FourTermSemilinearTraceR23

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem powers_linearIndependent (sigma : K ≃+* K) (hsigma : orderOf sigma = 4) :
    LinearIndependent K (fun j : Fin 4 => fun a : K => (sigma ^ j.val) a) := by
  apply (linearIndependent_monoidHom K K).comp
    (fun j : Fin 4 => (sigma ^ j.val).toRingHom.toMonoidHom)
  intro i j h
  apply Fin.ext
  apply pow_injOn_Iio_orderOf (x := sigma)
    (by simpa only [hsigma, Set.mem_Iio] using i.isLt)
    (by simpa only [hsigma, Set.mem_Iio] using j.isLt)
  ext a
  exact DFunLike.congr_fun h a

def trace (T : V →+ V) (v : V) : V :=
  ∑ j : Fin 4, (T : V → V)^[j.val] v

theorem trace_fixed (T : V →+ V) (hfour : ∀ v, T (T (T (T v))) = v) (v : V) :
    T (trace T v) = trace T v := by
  simp only [trace, Fin.sum_univ_four]
  change T (v + T v + T (T v) + T (T (T v))) =
    v + T v + T (T v) + T (T (T v))
  simp only [map_add, hfour]
  abel

theorem iterate_smul (T : V →+ V) (sigma : K ≃+* K)
    (hsmul : ∀ a v, T (a • v) = sigma a • T v)
    (m : ℕ) (a : K) (v : V) :
    (T : V → V)^[m] (a • v) = (sigma ^ m) a • (T : V → V)^[m] v := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih, hsmul,
        Function.iterate_succ_apply', pow_succ', RingAut.mul_apply]

theorem span_fixed (T : V →+ V) (sigma : K ≃+* K)
    (hsigma : orderOf sigma = 4)
    (hsmul : ∀ a v, T (a • v) = sigma a • T v)
    (hfour : ∀ v, T (T (T (T v))) = v) :
    Submodule.span K {v : V | T v = v} = ⊤ := by
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply le_antisymm _ bot_le
  intro ell hell
  change ell = 0
  ext v
  have hzero :
      ∑ j : Fin 4, ell ((T : V → V)^[j.val] v) •
        (fun a : K => (sigma ^ j.val) a) = 0 := by
    ext a
    change (∑ j : Fin 4, ell ((T : V → V)^[j.val] v) * (sigma ^ j.val) a) = 0
    have h := (Submodule.mem_dualAnnihilator ell).mp hell (trace T (a • v))
      (Submodule.subset_span (trace_fixed T hfour (a • v)))
    simpa only [trace, map_sum, iterate_smul T sigma hsmul, map_smul,
      smul_eq_mul, mul_comm] using h
  have h := (Fintype.linearIndependent_iff.mp
    (powers_linearIndependent sigma hsigma))
    (fun j : Fin 4 => ell ((T : V → V)^[j.val] v)) hzero (0 : Fin 4)
  simpa only [Fin.val_zero, Function.iterate_zero_apply, LinearMap.zero_apply] using h

theorem exists_fixed_basis {I : Type*} (b : Module.Basis I K V)
    (T : V →+ V) (sigma : K ≃+* K) (hsigma : orderOf sigma = 4)
    (hsmul : ∀ a v, T (a • v) = sigma a • T v)
    (hfour : ∀ v, T (T (T (T v))) = v) :
    ∃ c : Module.Basis I K V, ∀ i, T (c i) = c i := by
  have hs := (span_fixed T sigma hsigma hsmul hfour).ge
  let c := Module.Basis.ofSpan hs
  refine ⟨c.reindex (c.indexEquiv b), ?_⟩
  intro i
  rw [Module.Basis.reindex_apply]
  change c ((c.indexEquiv b).symm i) ∈ {v : V | T v = v}
  exact Module.Basis.ofSpan_subset hs (Set.mem_range_self _)

end Feit.FourTermSemilinearTraceR23
