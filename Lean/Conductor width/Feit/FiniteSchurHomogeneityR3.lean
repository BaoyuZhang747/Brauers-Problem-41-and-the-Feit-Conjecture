import Feit.FiniteJacobiTrudiR3
import Feit.FiniteHomogeneousSymmetricR3

/-! Homogeneity of the actual finite Jacobi--Trudi construction, including its
negative-index zero convention. This places the concrete Schur determinant in
the finite homogeneous symmetric coefficient space, without a basis premise.
-/
noncomputable section
open scoped BigOperators
namespace Feit.FiniteSchurHomogeneityR3
open MvPolynomial FiniteJacobiTrudiR3 FiniteHomogeneousSymmetricR3
variable (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommRing R]

omit [Fintype σ] [DecidableEq σ] in
theorem variable_multiset_homogeneous (s : Multiset σ) :
    ((s.map (X : σ → MvPolynomial σ R)).prod).IsHomogeneous s.card := by
  induction s using Multiset.induction_on with
  | empty => simpa using (isHomogeneous_one (σ := σ) (R := R))
  | @cons i s ih =>
    simpa [Multiset.map_cons, Multiset.prod_cons, Nat.add_comm] using
      (isHomogeneous_X R i).mul ih

theorem hsymm_homogeneous (d : ℕ) : (hsymm σ R d).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro s _
  simpa only [s.property] using variable_multiset_homogeneous σ R s.val

theorem h_homogeneous (d : ℤ) : (h σ R d).IsHomogeneous d.toNat := by
  unfold h
  split_ifs
  · exact hsymm_homogeneous σ R _
  · exact isHomogeneous_zero σ R _

theorem jacobiTrudi_homogeneous {r : ℕ} (μ : Fin r → ℕ) :
    (jacobiTrudi σ R μ).IsHomogeneous (∑ i, μ i) := by
  rw [jacobiTrudi, Matrix.det_apply']
  apply IsHomogeneous.sum
  intro e _
  have hp : (∏ i, matrix σ R μ (e i) i).IsHomogeneous (∑ i, μ i) := by
    by_cases hpos : ∀ i, 0 ≤ (μ (e i) : ℤ) - (e i).val + (i.val : ℤ)
    · have hsum : (∑ i, ((μ (e i) : ℤ) - (e i).val + (i.val : ℤ)).toNat) = ∑ i, μ i := by
        apply Int.ofNat_injective
        change ((∑ i, ((μ (e i) : ℤ) - (e i).val + (i.val : ℤ)).toNat : ℕ) : ℤ) = ((∑ i, μ i : ℕ) : ℤ)
        simp only [Nat.cast_sum]
        simp_rw [Int.toNat_of_nonneg (hpos _)]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [Equiv.sum_comp e (fun i : Fin r => (μ i : ℤ)),
          Equiv.sum_comp e (fun i : Fin r => (i.val : ℤ))]
        ring
      rw [← hsum]
      exact IsHomogeneous.prod _ _ _ fun i _ => h_homogeneous σ R _
    · push Not at hpos
      obtain ⟨i, hi⟩ := hpos
      have hz : ∏ j, matrix σ R μ (e j) j = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        exact h_of_neg σ R _ hi
      rw [hz]
      exact isHomogeneous_zero σ R _
  convert hp.C_mul ((Equiv.Perm.sign e : ℤ) : R) using 1 <;> simp

/-- The literal determinant, indexed by the finite zero-padded partition set. -/
def schurVector (n d : ℕ) (μ : Shapes n d) : space R n d :=
  ⟨jacobiTrudi (Fin n) R (rows μ), by
    constructor
    · change (jacobiTrudi (Fin n) R (rows μ)).IsHomogeneous d
      simpa only [sum_rows] using jacobiTrudi_homogeneous (Fin n) R (rows μ)
    · exact jacobiTrudi_isSymmetric (Fin n) R (rows μ)⟩

@[simp] theorem schurVector_val (n d : ℕ) (μ : Shapes n d) :
    (schurVector R n d μ).val = jacobiTrudi (Fin n) R (rows μ) := rfl

end Feit.FiniteSchurHomogeneityR3
