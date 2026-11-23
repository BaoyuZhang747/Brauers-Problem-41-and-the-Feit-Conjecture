import Feit.FiniteTorusCharacterFourierR3

/-! The actual finite torus-character Fourier polynomial is homogeneous of
its total torus degree and symmetric independently in every scalar-orbit
alphabet. The genuine character weights are retained in every summand.
These are direct polynomial consequences of the constructed orbit degree
divisibility, not a character-formula or orbit-separation assumption. -/

noncomputable section
open scoped BigOperators
namespace Feit.TorusFourierWeightedR3
open MvPolynomial FiniteTorusCharacterFourierR3 BoundedPermutationOrbitsR3

variable {T R : Type*} [Group T] [CommRing R] (φ : MulAut T) (n : ℕ)

def weight (x : BoundedOrbits φ.toEquiv n × Fin n) : ℕ :=
  degree φ.toEquiv x.1

theorem orbitPower_weighted (o : BoundedOrbits φ.toEquiv n) (j : ℕ) :
    (orbitPower (R := R) φ n o j).IsWeightedHomogeneous
      (weight φ n) (j * degree φ.toEquiv o) := by
  apply IsWeightedHomogeneous.sum
  intro i _
  simpa only [nsmul_eq_mul, Nat.cast_id, weight] using
    (isWeightedHomogeneous_X R (weight φ n) (o, i)).pow j

theorem rename_orbitPower (s : ∀ _ : BoundedOrbits φ.toEquiv n,
    Equiv.Perm (Fin n)) (o : BoundedOrbits φ.toEquiv n) (j : ℕ) :
    rename (FiniteGreenAlphabetR3.alphabetPermutation n s)
      (orbitPower (R := R) φ n o j) = orbitPower φ n o j := by
  simp only [orbitPower, map_sum, map_pow, rename_X]
  exact Equiv.sum_comp (s o) (fun i => (X (o, i) :
    MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) R) ^ j)

variable (r : ℕ) (hr : 0 < r) (hrn : r ≤ n) [Fintype (fixedTorus φ r)]

theorem fourierPower_weighted (ξ : fixedTorus φ r →* Rˣ) :
    (fourierPower φ n r hr hrn ξ).IsWeightedHomogeneous (weight φ n) r := by
  classical
  unfold fourierPower
  apply (weightedHomogeneousSubmodule R (weight φ n) r).smul_mem
  apply IsWeightedHomogeneous.sum
  intro x _
  apply (weightedHomogeneousSubmodule R (weight φ n) r).smul_mem
  rw [mem_weightedHomogeneousSubmodule]
  simpa only [Nat.div_mul_cancel
    (BoundedOrbitFixedPointSumR3.fixedOrbit_degree_dvd φ.toEquiv n r hr hrn x)] using
    orbitPower_weighted (R := R) φ n (scalarOrbit φ n r hr hrn x)
      (r / degree φ.toEquiv (scalarOrbit φ n r hr hrn x))

theorem rename_fourierPower (s : ∀ _ : BoundedOrbits φ.toEquiv n,
    Equiv.Perm (Fin n)) (ξ : fixedTorus φ r →* Rˣ) :
    rename (FiniteGreenAlphabetR3.alphabetPermutation n s)
      (fourierPower φ n r hr hrn ξ) = fourierPower φ n r hr hrn ξ := by
  unfold fourierPower
  rw [map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul, rename_orbitPower]

end Feit.TorusFourierWeightedR3
