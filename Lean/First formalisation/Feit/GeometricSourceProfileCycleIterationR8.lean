import Feit.GeometricSourceProfileCycleCoordinatesR7

/-! The existing source profile permutation traverses each literal cycle
degree once. These identities use the original index equivalence, not a
chosen enumeration of abstract permutation orbits. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.GeometricSourceProfileCycleIterationR8
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open GeometricSourceTorusTermsR6 GeometricSourceProfileCycleCoordinatesR7

theorem rotate_zero (r : ℕ) (hr : 0 < r) (j : Fin r) :
    (finRotate r)^[j.val] (⟨0, hr⟩ : Fin r) = j := by
  letI : NeZero r := ⟨hr.ne'⟩
  rw [← finCycle_eq_finRotate_iterate (k := j)]
  change (0 : Fin r) + j = j
  exact zero_add j

theorem rotate_period (r : ℕ) (hr : 0 < r) :
    (finRotate r)^[r] (⟨0, hr⟩ : Fin r) = ⟨0, hr⟩ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hh := rotate_zero (r + 1) hr (Fin.last r)
  change (finRotate (r + 1))^[r] (⟨0, hr⟩ : Fin (r + 1)) = Fin.last r at hh
  rw [Function.iterate_succ_apply', hh]
  exact finRotate_last

variable {T : Type*} [CommGroup T] (φ : MulAut T) (m n : ℕ)
  [Finite (fixedTorus φ m)] (mu : Labels φ m ℂ n)

theorem permutation_iterate_index (c : Cycle φ m n mu)
    (j : Fin (cycleDegree φ m n mu c)) (k : ℕ) :
    (permutation φ m n mu)^[k]
      (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu ⟨c, j⟩) =
    GeometricSourceCycleMatrixR6.indexEquiv φ m n mu
      ⟨c, (finRotate (cycleDegree φ m n mu c))^[k] j⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, permutation_index,
      Function.iterate_succ_apply']

theorem permutation_from_zero (c : Cycle φ m n mu)
    (j : Fin (cycleDegree φ m n mu c)) :
    (permutation φ m n mu)^[j.val]
      (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu
        ⟨c, ⟨0, cycleDegree_pos φ m n mu c⟩⟩) =
      GeometricSourceCycleMatrixR6.indexEquiv φ m n mu ⟨c, j⟩ := by
  rw [permutation_iterate_index, rotate_zero]

theorem permutation_period (c : Cycle φ m n mu) :
    (permutation φ m n mu)^[cycleDegree φ m n mu c]
      (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu
        ⟨c, ⟨0, cycleDegree_pos φ m n mu c⟩⟩) =
      GeometricSourceCycleMatrixR6.indexEquiv φ m n mu
        ⟨c, ⟨0, cycleDegree_pos φ m n mu c⟩⟩ := by
  rw [permutation_iterate_index, rotate_period]

theorem prod_profile_cycles {A : Type*} [CommMonoid A] (f : Fin n → A) :
    (∏ c : Cycle φ m n mu, ∏ j ∈ Finset.range (cycleDegree φ m n mu c),
      f ((permutation φ m n mu)^[j]
        (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu
          ⟨c, ⟨0, cycleDegree_pos φ m n mu c⟩⟩))) = ∏ i, f i := by
  calc
    _ = ∏ c : Cycle φ m n mu, ∏ j : Fin (cycleDegree φ m n mu c),
        f (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu ⟨c, j⟩) := by
      apply Finset.prod_congr rfl
      intro c _
      rw [← Fin.prod_univ_eq_prod_range]
      apply Finset.prod_congr rfl
      intro j _
      rw [permutation_from_zero]
    _ = ∏ z : Index φ m n mu,
        f (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu z) :=
      (Fintype.prod_sigma (fun z : Index φ m n mu =>
        f (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu z))).symm
    _ = _ := Equiv.prod_comp (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu) f

end Feit.GeometricSourceProfileCycleIterationR8
