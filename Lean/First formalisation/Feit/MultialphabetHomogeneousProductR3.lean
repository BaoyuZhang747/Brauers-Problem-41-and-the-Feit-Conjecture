import Feit.MultialphabetExponentCoordinatesR3

/-! Literal products of homogeneous polynomials renamed into disjoint
alphabets. Finite monomial reconstruction and actual exponent assembly
derive the coefficient product formula and local-degree vanishing. No
symmetry, distinguished polynomial family, or coefficient assertion is
assumed. -/

noncomputable section
namespace Feit.MultialphabetHomogeneousProductR3
open MvPolynomial FiniteHomogeneousSymmetricR3 MultialphabetExponentCoordinatesR3
open scoped BigOperators

variable {R O : Type*} [CommSemiring R] [Fintype O] [DecidableEq O] (n : ℕ)

theorem renamed_exponent_apply (a : Fin n →₀ ℕ) (o z : O) (j : Fin n) :
    a.mapDomain (fun x => (o,x)) (z,j) = if o = z then a j else 0 := by
  by_cases h : o = z
  · subst z
    rw [if_pos rfl]
    exact Finsupp.mapDomain_apply (fun _ _ h => (Prod.mk.inj h).2) a j
  · rw [if_neg h]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨x, hx⟩
    exact h (congrArg Prod.fst hx)

theorem assemble_eq_sum (a : ∀ _ : O, Fin n →₀ ℕ) :
    assemble n a = ∑ o, (a o).mapDomain (fun j => (o,j)) := by
  ext ⟨o,j⟩
  simp [assemble_apply, Finsupp.finsetSum_apply, renamed_exponent_apply]

theorem assemble_exponents_injective (k : O → ℕ) :
    Function.Injective (fun a : ∀ o, Exponents n (k o) => assemble n (fun o => (a o).val)) := by
  intro a b h
  funext o
  apply Subtype.ext
  have he := congrArg (fun x => group n x o) h
  simpa only [group_assemble] using he

/-- The literal polynomial product in the actual disjoint variable alphabets. -/
def product (p : O → MvPolynomial (Fin n) R) : MvPolynomial (O × Fin n) R :=
  ∏ o, rename (fun j => (o,j)) (p o)

theorem product_expansion (k : O → ℕ) (p : O → MvPolynomial (Fin n) R)
    (hp : ∀ o, (p o).IsHomogeneous (k o)) :
    product n p = ∑ a : ∀ o, Exponents n (k o),
      monomial (assemble n (fun o => (a o).val)) (∏ o, coeff (a o).val (p o)) := by
  have he : ∀ o, rename (fun j => (o,j)) (p o) =
      ∑ a : Exponents n (k o),
        rename (fun j => (o,j)) (monomial a.val (coeff a.val (p o))) := by
    intro o
    have h := congrArg (rename (fun j => (o,j)))
      (reconstruction_coordinates R n (k o) ⟨p o, hp o⟩)
    simpa only [reconstruction, map_sum, homogeneousCoordinates_apply] using h.symm
  unfold product
  simp_rw [he]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [rename_monomial]
  rw [← monomial_sum_prod, ← assemble_eq_sum]

theorem coeff_product (k : O → ℕ) (p : O → MvPolynomial (Fin n) R)
    (hp : ∀ o, (p o).IsHomogeneous (k o)) (a : ∀ o, Exponents n (k o)) :
    coeff (assemble n (fun o => (a o).val)) (product n p) =
      ∏ o, coeff (a o).val (p o) := by
  classical
  rw [product_expansion n k p hp, coeff_sum]
  simp only [coeff_monomial]
  have he : ∀ b : ∀ o, Exponents n (k o),
      assemble n (fun o => (b o).val) = assemble n (fun o => (a o).val) ↔ b = a :=
    fun _ => (assemble_exponents_injective n k).eq_iff
  simp only [he]
  simp

theorem coeff_product_eq_zero_of_degree_ne (k : O → ℕ)
    (p : O → MvPolynomial (Fin n) R) (hp : ∀ o, (p o).IsHomogeneous (k o))
    (a : (O × Fin n) →₀ ℕ) (o : O) (ha : (group n a o).degree ≠ k o) :
    coeff a (product n p) = 0 := by
  classical
  rw [product_expansion n k p hp, coeff_sum]
  apply Finset.sum_eq_zero
  intro b _
  rw [coeff_monomial, if_neg]
  intro hb
  apply ha
  rw [← hb, group_assemble]
  exact (b o).property

end Feit.MultialphabetHomogeneousProductR3
