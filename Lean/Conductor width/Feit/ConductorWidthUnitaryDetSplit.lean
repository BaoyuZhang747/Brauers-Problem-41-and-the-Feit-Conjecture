import Feit.ConductorWidthSplitComplete
import Mathlib.LinearAlgebra.Determinant

/-! Determinants from actual split scalar blocks. The direct-sum basis is
constructed from the inclusion/projection maps and the dimension sum;
no determinant formula for an unspecified decomposition is assumed. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidthUnitaryDetSplit
open Representation ConductorWidthSplitComplete

variable {G : Type} {I V : Type*} [Group G] [Finite G] [Fintype I]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {W : I → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  [∀ i, FiniteDimensional ℂ (W i)]
  (ρ : Representation ℂ G V) (σ : ∀ i, Representation ℂ G (W i))
  (inc : ∀ i, IntertwiningMap (σ i) ρ) (proj : ∀ i, IntertwiningMap ρ (σ i))
  (hself : ∀ i (v : W i), proj i (inc i v) = v)
  (horth : ∀ i j, i ≠ j → ∀ v : W j, proj i (inc j v) = 0)
  (hdim : (∑ i, Module.finrank ℂ (W i)) = Module.finrank ℂ V)

def splitEquiv : (∀ i, W i) ≃ₗ[ℂ] V :=
  LinearEquiv.ofBijective (sumInclusion ρ σ inc)
    ⟨sumInclusion_injective ρ σ inc proj hself horth,
      sumInclusion_surjective ρ σ inc proj hself horth hdim⟩

theorem splitEquiv_single (i : I) (v : W i) :
    splitEquiv ρ σ inc proj hself horth hdim (Pi.single i v) = inc i v := by
  change (∑ j, inc j (Pi.single i v j)) = inc i v
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, map_zero]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

include proj hself horth hdim in
theorem det_of_component_scalars (T : Module.End ℂ V) (a : I → ℂ)
    (hT : ∀ i (v : W i), T (inc i v) = inc i (a i • v)) :
    LinearMap.det T = ∏ i, (a i) ^ Module.finrank ℂ (W i) := by
  let b (i : I) := Module.Free.chooseBasis ℂ (W i)
  let B := Pi.basis b
  let E := splitEquiv ρ σ inc proj hself horth hdim
  let C := B.map E
  have ht (j : Σ i, Module.Free.ChooseBasisIndex ℂ (W i)) :
      T (C j) = a j.1 • C j := by
    change T (E (B j)) = a j.1 • E (B j)
    rw [Pi.basis_apply, splitEquiv_single, hT, map_smul]
  have hm : LinearMap.toMatrix C C T = Matrix.diagonal (fun j => a j.1) := by
    ext i j
    rw [LinearMap.toMatrix_apply', ht, map_smul]
    simp only [Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
      Matrix.diagonal_apply]
    by_cases he : i = j
    · subst j
      simp
    · simp [he, Ne.symm he]
  rw [← LinearMap.det_toMatrix C, hm, Matrix.det_diagonal, Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Finset.prod_const, Finset.card_univ, ← Module.finrank_eq_card_basis (b i)]

end Feit.ConductorWidthUnitaryDetSplit
