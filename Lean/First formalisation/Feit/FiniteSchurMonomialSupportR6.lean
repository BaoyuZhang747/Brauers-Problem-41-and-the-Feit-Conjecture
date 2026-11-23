import Feit.FiniteSortedPrefixR6
import Feit.SchurMonomialTriangularityInputR6
import Feit.FiniteAdamsProductExpandR6

/-! Derive arbitrary monomial support from the source-reviewed sorted
integer Jacobi--Trudi coefficient input. Sorting and symmetry are proved
operations; the resulting Adams/product bounds and top coefficient are
consequences, not part of the published input. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteSchurMonomialSupportR6
open MvPolynomial FiniteHomogeneousSymmetricR3 FiniteShapeDominanceR3
open FiniteJacobiTrudiR3 FiniteSchurHomogeneityR3
open FiniteAdamsProductSupportR6 FiniteSortedPrefixR6 SchurMonomialTriangularityInputR6
open FiniteAdamsProductExpandR6

variable {n d : ℕ}

def sorting (u : Fin n →₀ ℕ) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun i => OrderDual.toDual (u i))

theorem sorting_antitone (u : Fin n →₀ ℕ) : Antitone (fun i => u (sorting u i)) :=
  Tuple.monotone_sort (fun i => OrderDual.toDual (u i))

def sortedShape (u : Fin n →₀ ℕ) (hu : u.degree=d) : Shapes n d :=
  ⟨fun i => ⟨u (sorting u i), by
    have hb := Finset.single_le_sum (f:=fun j : Fin n => u j)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ (sorting u i))
    rw [← Finsupp.degree_eq_sum,hu] at hb
    omega⟩,
    (fun _ _ h => sorting_antitone u h), by
      change (∑ i, u (sorting u i)) = d
      rw [Equiv.sum_comp,← Finsupp.degree_eq_sum,hu]⟩

@[simp] theorem sortedShape_rows (u : Fin n →₀ ℕ) (hu : u.degree=d) (i : Fin n) :
    rows (sortedShape u hu) i = u (sorting u i) := rfl

theorem rowExponent_sortedShape (u : Fin n →₀ ℕ) (hu : u.degree=d) :
    rowExponent (sortedShape u hu) = u.mapDomain (sorting u).symm := by
  ext i
  simp only [rowExponent_apply,sortedShape_rows,Finsupp.mapDomain_equiv_apply,
    Equiv.symm_symm]

theorem prefix_rowExponent (ν : Shapes n d) (k : ℕ) :
    prefixSum (rowExponent ν) k = rowPrefix ν k := by
  apply Finset.sum_congr rfl
  intro i _
  unfold padded paddedRow
  split_ifs <;> rfl

theorem prefixLE_sortedShape (u : Fin n →₀ ℕ) (hu : u.degree=d) :
    PrefixLE u (rowExponent (sortedShape u hu)) := by
  intro k
  have hb := prefix_permutation_le (rowExponent (sortedShape u hu))
    (by simpa only [rowExponent_apply,sortedShape_rows] using sorting_antitone u)
    (sorting u).symm k
  simpa only [rowExponent_apply,sortedShape_rows,Equiv.apply_symm_apply,
    ← prefix_eq_sum_filter] using hb

theorem coeff_sortedShape {R : Type*} [CommSemiring R] (f : MvPolynomial (Fin n) R)
    (hf : f.IsSymmetric) (u : Fin n →₀ ℕ) (hu : u.degree=d) :
    f.coeff (rowExponent (sortedShape u hu)) = f.coeff u := by
  calc
    _ = (MvPolynomial.rename (sorting u).symm f).coeff (rowExponent (sortedShape u hu)) :=
      congrArg (fun p : MvPolynomial (Fin n) R => p.coeff _) (hf (sorting u).symm).symm
    _ = _ := by
      rw [rowExponent_sortedShape,MvPolynomial.coeff_rename_mapDomain _ (sorting u).symm.injective]

theorem integer_schur_bounded (ht : SchurMonomialTriangularityInput) (ν : Shapes n d) :
    BoundedBy (jacobiTrudi (Fin n) ℤ (rows ν)) (rowExponent ν) := by
  intro u hcoeff
  have hh : (jacobiTrudi (Fin n) ℤ (rows ν)).IsHomogeneous d := by
    simpa only [sum_rows] using jacobiTrudi_homogeneous (Fin n) ℤ (rows ν)
  have hu : u.degree=d := by
    by_contra hn
    exact hcoeff (hh.coeff_eq_zero hn)
  have hc : (jacobiTrudi (Fin n) ℤ (rows ν)).coeff (rowExponent (sortedShape u hu)) ≠ 0 := by
    rw [coeff_sortedShape _ (jacobiTrudi_isSymmetric _ _ _) u hu]
    exact hcoeff
  have hdom : Dominates ν (sortedShape u hu) := by
    by_contra hn
    exact hc (monomial_eq_zero ht ν _ hn)
  intro k
  apply (prefixLE_sortedShape u hu k).trans
  simpa only [prefix_rowExponent] using hdom k

theorem schur_bounded {R : Type*} [CommRing R] (ht : SchurMonomialTriangularityInput)
    (ν : Shapes n d) : BoundedBy (jacobiTrudi (Fin n) R (rows ν)) (rowExponent ν) := by
  intro u hu
  apply integer_schur_bounded ht ν u
  intro hz
  apply hu
  rw [← map_jacobiTrudi (Fin n) ℤ (Int.castRingHom R),MvPolynomial.coeff_map,hz,map_zero]

theorem schur_top {R : Type*} [CommRing R] (ht : SchurMonomialTriangularityInput)
    (ν : Shapes n d) : (jacobiTrudi (Fin n) R (rows ν)).coeff (rowExponent ν) = 1 := by
  rw [← map_jacobiTrudi (Fin n) ℤ (Int.castRingHom R),MvPolynomial.coeff_map,monomial_diagonal ht,map_one]

variable {O R : Type*} [DecidableEq O] [CommRing R]

section ShapeSum
variable [Fintype O] (w k : O → ℕ) (ν : ∀ o, Shapes n (k o))

omit [DecidableEq O] in
theorem sum_weighted_rows :
    (∑ i : Fin n, ∑ o, w o * rows (ν o) i) = ∑ o, w o * k o := by
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,sum_rows]

def weightedShape : Shapes n (∑ o, w o * k o) :=
  ⟨fun i => ⟨∑ o, w o * rows (ν o) i, by
    have hb := Finset.single_le_sum (f:=fun j : Fin n => ∑ o, w o * rows (ν o) j)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [sum_weighted_rows w k ν] at hb
    omega⟩,
    (fun i j hij => Finset.sum_le_sum (fun o _ =>
      Nat.mul_le_mul_left _ (rows_antitone (ν o) hij))),
    sum_weighted_rows w k ν⟩

@[simp] theorem weightedShape_rows (i : Fin n) :
    rows (weightedShape w k ν) i = ∑ o, w o * rows (ν o) i := rfl

theorem rowExponent_weightedShape :
    rowExponent (weightedShape w k ν) = ∑ o, w o • rowExponent (ν o) := by
  ext i
  simp only [rowExponent_apply,weightedShape_rows,Finsupp.finsetSum_apply,Finsupp.smul_apply,
    smul_eq_mul]

end ShapeSum

theorem schur_adams_prod_bounded (ht : SchurMonomialTriangularityInput)
    (s : Finset O) (w k : O → ℕ) (ν : ∀ o, Shapes n (k o)) :
    BoundedBy (∏ o∈s, MvPolynomial.expand (w o) (jacobiTrudi (Fin n) R (rows (ν o))))
      (∑ o∈s, w o • rowExponent (ν o)) :=
  bounded_adams_prod s w _ _ (fun o _ => schur_bounded ht (ν o))

theorem schur_adams_prod_top (ht : SchurMonomialTriangularityInput)
    (s : Finset O) (w k : O → ℕ) (hw : ∀ o∈s, w o≠0) (ν : ∀ o, Shapes n (k o)) :
    (∏ o∈s, MvPolynomial.expand (w o) (jacobiTrudi (Fin n) R (rows (ν o)))).coeff
      (∑ o∈s, w o • rowExponent (ν o)) = 1 := by
  rw [coeff_adams_prod_top s w hw _ _ (fun o _ => schur_bounded ht (ν o))]
  simp only [schur_top ht,Finset.prod_const_one]

theorem schur_adams_full_bounded [Fintype O] (ht : SchurMonomialTriangularityInput)
    (w k : O → ℕ) (ν : ∀ o, Shapes n (k o)) :
    BoundedBy (∏ o, MvPolynomial.expand (w o) (jacobiTrudi (Fin n) R (rows (ν o))))
      (rowExponent (weightedShape w k ν)) := by
  rw [rowExponent_weightedShape]
  exact schur_adams_prod_bounded ht Finset.univ w k ν

theorem schur_adams_full_top [Fintype O] (ht : SchurMonomialTriangularityInput)
    (w k : O → ℕ) (hw : ∀ o, w o≠0) (ν : ∀ o, Shapes n (k o)) :
    (∏ o, MvPolynomial.expand (w o) (jacobiTrudi (Fin n) R (rows (ν o)))).coeff
      (rowExponent (weightedShape w k ν)) = 1 := by
  rw [rowExponent_weightedShape]
  exact schur_adams_prod_top ht Finset.univ w k (fun o _ => hw o) ν

end Feit.FiniteSchurMonomialSupportR6
