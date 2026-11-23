import Feit.MultialphabetInjectedProductR6

/-! Exact transport from a selected finite-alphabet tensor allocation to an
equivalent family of actual scalar fibers.  Local degree equalities are
derived from equality of the constructed patterns.  Only literal polynomial
products and degree casts are involved. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MultialphabetSelectedTensorR6
open MultialphabetHallLittlewoodBasisR3 SupportedSingleAlphabetR6
open MultialphabetInjectedProductR6

variable {O B C : Type*} [Fintype O] [DecidableEq O] [Fintype B] [Fintype C]
  (R : Type*) [CommRing R] (w : O → ℕ) (n N : ℕ)
  (j : B → O) (hj : Function.Injective j) (d : B → ℕ)
  (hd : ∀ b, d b ≤ N) (ht : (∑ b, w (j b)*d b) = N)
  (i : Index w n N) (k : C → O) (hk : Function.Injective k)
  (e : B ≃ C) (he : ∀ b, j b = k (e b))
  (D : C → ℕ) (hD : ∀ c, (i.1.val (k c)).val = D c)
  (hi : pattern w N j hj d hd ht = i.1)

include he hD hi in
omit [Fintype C] in
theorem degree_eq (b : B) : d b = D (e b) := by
  have hh := congrArg (fun z => (z.val (j b)).val) hi
  change (values N j d hd (j b)).val = (i.1.val (j b)).val at hh
  rw [values_at N j hj d hd b, he b, hD (e b)] at hh
  exact hh

def reindexedFactors (P : ∀ b, FiniteHomogeneousSymmetricR3.space R n (d b))
    (c : C) : FiniteHomogeneousSymmetricR3.space R n (D c) :=
  castSpace n ((degree_eq w n N j hj d hd ht i k e he D hD hi (e.symm c)).trans
    (congrArg D (e.apply_symm_apply c))) (P (e.symm c))

include hk in
theorem product_eq_sparse
    (hz : ∀ o, o ∉ Set.range k → (i.1.val o).val = 0)
    (P : ∀ b, FiniteHomogeneousSymmetricR3.space R n (d b)) :
    MultialphabetInjectedProductR6.product w n N j hj d hd ht R P =
      MultialphabetSparseProductR6.sparseVector R w n N i k D hD hz
        (reindexedFactors R w n N j hj d hd ht i k e he D hD hi P) := by
  apply Subtype.ext
  rw [MultialphabetInjectedProductR6.product_val,
    MultialphabetSparseProductR6.sparseVector_val R w n N i k hk]
  calc
    _ = ∏ b : B, MvPolynomial.rename (fun a => (k (e b),a))
        (reindexedFactors R w n N j hj d hd ht i k e he D hD hi P (e b)).val := by
      apply Finset.prod_congr rfl
      intro b _
      simp only [reindexedFactors, castSpace_val, he b]
      exact congrArg (MvPolynomial.rename (fun a => (k (e b),a)))
        (congrArg (fun z => (P z).val) (e.symm_apply_apply b)).symm
    _ = _ := Equiv.prod_comp e (fun c : C => MvPolynomial.rename (fun a => (k c,a))
      (reindexedFactors R w n N j hj d hd ht i k e he D hD hi P c).val)

end Feit.MultialphabetSelectedTensorR6
