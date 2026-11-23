import Feit.IntegralPermutationDetector

/-!
# An odd fixed coefficient from an actual integral change of basis

The isomorphism below is an actual Z-linear equivalence of the two finite
permutation lattices. Its inverse coefficients and their equivariance are
derived, rather than supplied as additional hypotheses. This is the integral
algebra step shared by the cyclic and abelian 2-group extension detectors.
The modular decomposition and ramification steps remain separate.
-/

noncomputable section
namespace Feit.IntegralBasicSetDetector

open scoped BigOperators

variable {P B C : Type*} [Group P] [MulAction P B] [MulAction P C]

/-- The actual permutation action on coefficient vectors. -/
def permute (p : P) : (B → ℤ) →ₗ[ℤ] (B → ℤ) where
  toFun f i := f (p⁻¹ • i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem permute_single [DecidableEq B] (p : P) (i : B) :
    permute p (Pi.single i (1 : ℤ)) = Pi.single (p • i) 1 := by
  ext j
  change (Pi.single i (1 : ℤ) : B → ℤ) (p⁻¹ • j) =
    (Pi.single (p • i) (1 : ℤ) : B → ℤ) j
  by_cases h : j = p • i
  · subst j
    simp
  · have h' : p⁻¹ • j ≠ i := by
      intro he
      apply h
      calc
        j = p • (p⁻¹ • j) := by simp
        _ = p • i := by rw [he]
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

/-- Equivariance of an actual linear equivalence forces equivariance of its
inverse, without a second representation-theoretic assumption. -/
theorem inverse_equivariant
    (T : (B → ℤ) ≃ₗ[ℤ] (C → ℤ))
    (hT : ∀ p : P, ∀ f, T (permute p f) = permute p (T f))
    (p : P) (f : C → ℤ) : T.symm (permute p f) = permute p (T.symm f) := by
  apply T.injective
  rw [T.apply_symm_apply, hT, T.apply_symm_apply]

/-- Every fixed basis vector has an odd coefficient at a fixed vector of
the other basis under a 2-group-equivariant integral basis change. -/
theorem exists_fixed_odd_coefficient [DecidableEq B] [Fintype C]
    (hP : IsPGroup 2 P)
    (T : (B → ℤ) ≃ₗ[ℤ] (C → ℤ))
    (hT : ∀ p : P, ∀ f, T (permute p f) = permute p (T f))
    (i : B) (hi : ∀ p : P, p • i = i) :
    ∃ j : C, (∀ p : P, p • j = j) ∧ Odd (T (Pi.single i (1 : ℤ)) j) := by
  classical
  let a : B → C → ℤ := fun i => T (Pi.single i 1)
  let b : C → B → ℤ := fun j => T.symm (Pi.single j 1)
  have ha : ∀ (p : P) i j, a (p • i) (p • j) = a i j := by
    intro p i j
    dsimp [a]
    rw [← permute_single, hT]
    simp [permute]
  have hb : ∀ (p : P) j i, b (p • j) (p • i) = b j i := by
    intro p j i
    dsimp [b]
    rw [← permute_single, inverse_equivariant T hT]
    simp [permute]
  have hexpand : (∑ j : C, (a i j) • Pi.single j (1 : ℤ)) = T (Pi.single i 1) := by
    simp_rw [← Pi.single_smul, smul_eq_mul, mul_one]
    exact LinearMap.sum_single_apply (fun _ : C => ℤ) (a i)
  have hdiag : ∑ j, a i j * b j i = 1 := by
    have he := congrFun (congrArg T.symm hexpand) i
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      LinearEquiv.symm_apply_apply, Pi.single_eq_same] at he
    exact he
  exact IntegralPermutationDetector.exists_fixed_odd_coefficient hP a b ha hb i hi hdiag

end Feit.IntegralBasicSetDetector
