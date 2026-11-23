import Feit.CoinducedDoubleCosetDecompositionR16
import Mathlib.LinearAlgebra.Basis.Basic

/-! A basis of the actual coinduced endomorphism space, assembled from its
proved double-coset components. Only individual retained-cell generators and
their line property, and vanishing of discarded components, are supplied. -/
noncomputable section
open scoped Classical
namespace Feit.CoinducedSupportBasisR17
open Representation CoinductionSupport CoinducedSupportEvaluationR16
open CoinducedDoubleCosetDecompositionR16

variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] (P : Subgroup G)
  (X : Representation K P V) [P.FiniteIndex]

abbrev End := IntertwiningMap (coind P.subtype X) (coind P.subtype X)

theorem kernel_ext (A B : End P X)
    (h : ∀ x v, kernel P X A x v = kernel P X B x v) : A = B := by
  apply hom_ext_supportedUnit P X (coind P.subtype X)
  intro v
  apply Subtype.ext
  funext x
  exact h x v

def componentLinear (c : Cell P) : End P X →ₗ[K] End P X where
  toFun := component P X c
  map_add' A B := by
    apply kernel_ext P X
    intro x v
    change kernel P X (component P X c (A + B)) x v =
      kernel P X (component P X c A) x v + kernel P X (component P X c B) x v
    by_cases hx : cellOf P x = c
    · simp only [component_kernel, if_pos hx]
      rfl
    · simp only [component_kernel, if_neg hx, add_zero]
  map_smul' a A := by
    apply kernel_ext P X
    intro x v
    change kernel P X (component P X c (a • A)) x v =
      a • kernel P X (component P X c A) x v
    by_cases hx : cellOf P x = c
    · simp only [component_kernel, if_pos hx]
      rfl
    · simp only [component_kernel, if_neg hx, smul_zero]

theorem component_of_support (c d : Cell P) (A : End P X)
    (hA : ∀ x v, cellOf P x ≠ d → kernel P X A x v = 0) :
    component P X c A = if c = d then A else 0 := by
  classical
  by_cases hcd : c = d
  · subst d
    rw [if_pos rfl]
    apply kernel_ext P X
    intro x v
    rw [component_kernel]
    by_cases hx : cellOf P x = c
    · rw [if_pos hx]
    · rw [if_neg hx, hA x v hx]
  · rw [if_neg hcd]
    apply kernel_ext P X
    intro x v
    change kernel P X (component P X c A) x v = 0
    rw [component_kernel]
    by_cases hx : cellOf P x = c
    · rw [if_pos hx]
      exact hA x v (fun hd => hcd (hx.symm.trans hd))
    · rw [if_neg hx]

variable (s : Finset (Cell P)) (B : s → End P X)
  (hne : ∀ i : s, B i ≠ 0)
  (hsupport : ∀ (i : s) x v, cellOf P x ≠ (i : Cell P) → kernel P X (B i) x v = 0)
  (hline : ∀ (i : s) (A : End P X), (∀ x v, cellOf P x ≠ (i : Cell P) → kernel P X A x v = 0) →
    ∃ a : K, A = a • B i)
  (hzero : ∀ c, c ∉ s → ∀ A : End P X, component P X c A = 0)

include hne hsupport in
theorem generators_linearIndependent : LinearIndependent K B := by
  classical
  refine (Fintype.linearIndependent_iff (ι := s) (R := K)
    (M := End P X) (v := B)).mpr ?_
  intro f hf i
  have hiso (j : s) : componentLinear P X (i : Cell P) (B j) =
      if j = i then B i else 0 := by
    change component P X (i : Cell P) (B j) = _
    rw [component_of_support P X _ _ _ (hsupport j)]
    by_cases hji : j = i
    · subst j
      simp
    · have hij : (i : Cell P) ≠ (j : Cell P) :=
        fun h => hji (Subtype.ext h.symm)
      simp only [if_neg hji, if_neg hij]
  have h := congrArg (componentLinear P X (i : Cell P)) hf
  simp only [map_sum, map_smul, map_zero] at h
  have hi : f i • B i = 0 := by simpa [hiso] using h
  exact (smul_eq_zero.mp hi).resolve_right (hne i)

include hline hzero in
theorem generators_span [Finite G] : Submodule.span K (Set.range B) = ⊤ := by
  classical
  apply top_unique
  intro A _
  rw [← sum_components P X A]
  apply Submodule.sum_mem
  intro c _
  by_cases hc : c ∈ s
  · obtain ⟨a, ha⟩ := hline ⟨c, hc⟩ (component P X c A) (by
      intro x v hx
      rw [component_kernel, if_neg hx])
    rw [ha]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩)
  · rw [hzero c hc A]
    exact Submodule.zero_mem _

variable [Finite G]

def basis : Module.Basis s K (End P X) :=
  Module.Basis.mk (generators_linearIndependent P X s B hne hsupport)
    (le_of_eq (generators_span P X s B hline hzero).symm)

theorem basis_apply (i : s) : basis P X s B hne hsupport hline hzero i = B i :=
  Module.Basis.mk_apply _ _ i

def coordinates : End P X ≃ₗ[K] (s → K) :=
  (basis P X s B hne hsupport hline hzero).equivFun

theorem coordinates_symm_apply (a : s → K) :
    (coordinates P X s B hne hsupport hline hzero).symm a = ∑ i, a i • B i := by
  classical
  rw [coordinates, Module.Basis.equivFun_symm_apply]
  simp only [basis_apply]

theorem reconstruction (A : End P X) :
    ∑ i, coordinates P X s B hne hsupport hline hzero A i • B i = A := by
  classical
  have h := Module.Basis.sum_equivFun (basis P X s B hne hsupport hline hzero) A
  simpa only [coordinates, basis_apply] using h

end Feit.CoinducedSupportBasisR17
