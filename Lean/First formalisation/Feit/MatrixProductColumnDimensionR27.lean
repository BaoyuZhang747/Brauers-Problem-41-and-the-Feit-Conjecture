import Feit.MatrixProductActionTraceR27
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Upgrade the actual column map by a dimension equality. Positive dimension
of the selected diagonal range supplies its nonzero input vector; simplicity
of the whole action is not assumed. -/
noncomputable section
namespace Feit.MatrixProductColumnDimensionR27
open scoped Matrix
open StandardMatrixProductCornerR2 MatrixProductConstituentRangesR2
  MatrixProductSimpleActionR27 MatrixProductActionTraceR27

variable {K : Type*} [Field K] {I : Type*} [Fintype I] [DecidableEq I]
  (n : I → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (ρ : MatrixProduct (K := K) n →ₐ[K] Module.End K V)

def columnEquiv (i : I) (j : n i) (v : V)
    (hv : ρ (matrixUnit n i j j) v ≠ 0)
    (hdim : Module.finrank K V = Fintype.card (n i)) : (n i → K) ≃ₗ[K] V :=
  LinearEquiv.ofInjectiveOfFinrankEq (columnMap n ρ i j v)
    (columnMap_injective n ρ i j v hv)
    (by simpa only [Module.finrank_pi] using hdim.symm)

theorem columnEquiv_apply (i : I) (j : n i) (v : V)
    (hv : ρ (matrixUnit n i j j) v ≠ 0)
    (hdim : Module.finrank K V = Fintype.card (n i)) (x : n i → K) :
    columnEquiv n ρ i j v hv hdim x = columnMap n ρ i j v x := rfl

theorem columnEquiv_covariance (i : I) (j : n i) (v : V)
    (hv : ρ (matrixUnit n i j j) v ≠ 0)
    (hdim : Module.finrank K V = Fintype.card (n i))
    (A : MatrixProduct (K := K) n) (x : n i → K) :
    columnEquiv n ρ i j v hv hdim (A i *ᵥ x) =
      ρ A (columnEquiv n ρ i j v hv hdim x) :=
  columnMap_covariance n ρ i j v A x

theorem exists_columnEquiv_of_multiplicity_pos (j₀ : ∀ i, n i) (i : I)
    (hm : 0 < multiplicity n ρ j₀ i)
    (hdim : Module.finrank K V = Fintype.card (n i)) :
    ∃ (v : V) (e : (n i → K) ≃ₗ[K] V),
      ρ (matrixUnit n i (j₀ i) (j₀ i)) v ≠ 0 ∧
      (∀ x, e x = columnMap n ρ i (j₀ i) v x) ∧
      ∀ A x, e (A i *ᵥ x) = ρ A (e x) := by
  change 0 < Module.finrank K
    (LinearMap.range (ρ (matrixUnit n i (j₀ i) (j₀ i)))) at hm
  obtain ⟨w, hw⟩ := (Module.finrank_pos_iff_exists_ne_zero.mp hm)
  obtain ⟨v, hv⟩ := w.property
  have hnv : ρ (matrixUnit n i (j₀ i) (j₀ i)) v ≠ 0 := by
    intro hzero
    apply hw
    apply Subtype.ext
    exact hv.symm.trans hzero
  refine ⟨v, columnEquiv n ρ i (j₀ i) v hnv hdim, hnv, ?_, ?_⟩
  · exact columnEquiv_apply n ρ i (j₀ i) v hnv hdim
  · exact columnEquiv_covariance n ρ i (j₀ i) v hnv hdim

end Feit.MatrixProductColumnDimensionR27
