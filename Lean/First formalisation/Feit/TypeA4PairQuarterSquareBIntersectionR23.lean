import Feit.TypeA4PairQuarterSquareHeightR23
import Feit.TypeA4PairPositiveBNontrivialR23

/-! The original B meets its conjugate by the inverse squared quarter-turn
in exactly the existing matrix torus. Both matrix supports are derived;
no longest-element, Bruhat, Weyl-quotient or group-comparison premise is used. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairQuarterSquareBIntersectionR23
open TypeA4PairIntegralRootMatricesR21 TypeA4PairTorusMatricesR21
open TypeA4PairQuarterTurnUnitR21 TypeA4PairQuarterTurnTorusInversionR22
open TypeA4PairPositiveRootHeightR23 TypeA4PairPositiveGeneratedHeightR23
open TypeA4PairPositiveTorusSubgroupR23 TypeA4PairPositiveBNontrivialR23
open TypeA4PairQuarterSquareHeightR23

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem quarterSquare_inv_conjugate_entry_eq_zero (M : Matrix Index Index k)
    (hM : ∀ a b, height a < height b → M a b = 0)
    (a b : Index) (hab : height b < height a) :
    (((quarterTurnUnit k ^ 2)⁻¹).val * M * (quarterTurnUnit k ^ 2).val) a b = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro y hy
  by_cases hyb : height y = -height b
  · have hleft : (((quarterTurnUnit k ^ 2)⁻¹).val * M) a y = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro x hx
      by_cases hax : height a = -height x
      · have hxy : height x < height y := by omega
        rw [hM x y hxy, mul_zero]
      · rw [quarterSquare_inv_entry_eq_zero k a x hax, zero_mul]
    rw [hleft, zero_mul]
  · rw [quarterSquare_entry_eq_zero k y b hyb, mul_zero]

theorem quarterSquare_inv_conjugate_positiveB_entry (v : (Matrix Index Index k)ˣ)
    (hv : v ∈ positiveB k) (a b : Index) (hab : height b < height a) :
    ((quarterTurnUnit k ^ 2)⁻¹ * v * quarterTurnUnit k ^ 2).val a b = 0 := by
  change (((quarterTurnUnit k ^ 2)⁻¹).val * v.val * (quarterTurnUnit k ^ 2).val) a b = 0
  exact quarterSquare_inv_conjugate_entry_eq_zero k v.val
    (positiveB_entry_eq_zero k v hv) a b hab

theorem mem_matrixTorus_of_opposite_support (v : (Matrix Index Index k)ˣ)
    (hv : v ∈ positiveB k)
    (hop : ∀ a b, height b < height a → v.val a b = 0) :
    v ∈ matrixTorus k := by
  obtain ⟨t, ⟨c, rfl⟩, u, hu, rfl⟩ := (mem_positiveB_iff k v).mp hv
  have he : torusUnit k c.toAdd * u = torusUnit k c.toAdd := by
    apply Units.ext
    ext a b
    by_cases hab : height a ≤ height b
    · change (Matrix.diagonal (fun z => (weight k c.toAdd z).val) * u.val) a b =
        Matrix.diagonal (fun z => (weight k c.toAdd z).val) a b
      rw [Matrix.diagonal_mul, hasPositiveHeight_of_mem k u hu a b hab]
      by_cases heq : a = b
      · subst b
        rw [Matrix.one_apply_eq, mul_one, Matrix.diagonal_apply_eq]
      · rw [Matrix.one_apply_ne heq, mul_zero, Matrix.diagonal_apply_ne _ heq]
    · have hlt : height b < height a := lt_of_not_ge hab
      have hne : a ≠ b := by
        intro h
        subst b
        exact (lt_irrefl _ hlt)
      have hz : (torusUnit k c.toAdd * u).val a b = 0 := hop a b hlt
      rw [hz]
      change 0 = Matrix.diagonal (fun z => (weight k c.toAdd z).val) a b
      exact (Matrix.diagonal_apply_ne _ hne).symm
  exact ⟨c, he.symm⟩

theorem positiveB_inf_quarterSquare_conjugate :
    positiveB k ⊓ (positiveB k).map (MulAut.conj ((quarterTurnUnit k ^ 2)⁻¹)) =
      matrixTorus k := by
  apply le_antisymm
  · intro x hx
    apply mem_matrixTorus_of_opposite_support k x hx.1
    rcases hx.2 with ⟨y, hy, he⟩
    intro a b hab
    rw [← he]
    change ((quarterTurnUnit k ^ 2)⁻¹ * y * ((quarterTurnUnit k ^ 2)⁻¹)⁻¹).val a b = 0
    rw [inv_inv]
    exact quarterSquare_inv_conjugate_positiveB_entry k y hy a b hab
  · intro x hx
    have hb : x ∈ positiveB k :=
      (show matrixTorus k ≤ positiveB k from le_sup_left) hx
    refine ⟨hb, x⁻¹, (positiveB k).inv_mem hb, ?_⟩
    change (MulAut.conj ((quarterTurnUnit k ^ 2)⁻¹)) x⁻¹ = x
    exact (square_conjugates_range_inverse k x⁻¹
      ((matrixTorus k).inv_mem hx)).trans (inv_inv x)

end Feit.TypeA4PairQuarterSquareBIntersectionR23
