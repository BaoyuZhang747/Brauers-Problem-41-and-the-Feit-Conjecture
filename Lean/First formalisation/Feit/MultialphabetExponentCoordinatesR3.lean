import Feit.FiniteGreenAlphabetR3
import Feit.FiniteHomogeneousSymmetricR3

/-! Exact finite decomposition of weighted monomial exponents into alphabet
degrees and local ordinary-degree exponents. The variables are literally
`O × Fin n`, matching the finite Green expression. Positive alphabet weights
derive all degree bounds; no graded decomposition is supplied as a premise. -/

noncomputable section
open scoped BigOperators
namespace Feit.MultialphabetExponentCoordinatesR3
open FiniteHomogeneousSymmetricR3

variable {O : Type*} [Fintype O] [DecidableEq O] (w : O → ℕ) (n N : ℕ)

def Patterns := {k : O → Fin (N+1) // ∑ o, w o * (k o).val = N}

instance : Fintype (Patterns w N) := inferInstanceAs
  (Fintype {k : O → Fin (N+1) // ∑ o, w o * (k o).val = N})

def ExponentData := Σ k : Patterns w N, ∀ o, Exponents n (k.val o).val

instance : Fintype (ExponentData w n N) := inferInstanceAs
  (Fintype (Σ k : Patterns w N, ∀ o, Exponents n (k.val o).val))

def WeightedExponents := {a : (O × Fin n) →₀ ℕ //
  Finsupp.weight (FiniteGreenAlphabetR3.weight w n) a = N}

def group (a : (O × Fin n) →₀ ℕ) (o : O) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => a (o,j))

def assemble (a : ∀ _ : O, Fin n →₀ ℕ) : (O × Fin n) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun x => a x.1 x.2)

omit [Fintype O] [DecidableEq O] in
@[simp] theorem group_apply (a : (O × Fin n) →₀ ℕ) (o : O) (j : Fin n) :
    group n a o j = a (o,j) := congrFun
      (Finsupp.equivFunOnFinite.apply_symm_apply (fun j => a (o,j))) j

omit [DecidableEq O] in
@[simp] theorem assemble_apply (a : ∀ _ : O, Fin n →₀ ℕ) (o : O) (j : Fin n) :
    assemble n a (o,j) = a o j := congrFun
      (Finsupp.equivFunOnFinite.apply_symm_apply (fun x : O × Fin n => a x.1 x.2)) (o,j)

@[simp] theorem group_assemble (a : ∀ _ : O, Fin n →₀ ℕ) (o : O) :
    group n (assemble n a) o = a o := by ext j; simp

@[simp] theorem assemble_group (a : (O × Fin n) →₀ ℕ) :
    assemble n (group n a) = a := by ext ⟨o,j⟩; simp

theorem weight_group (a : (O × Fin n) →₀ ℕ) :
    Finsupp.weight (FiniteGreenAlphabetR3.weight w n) a =
      ∑ o, w o * (group n a o).degree := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_prod_type]
  simp only [Finsupp.degree_eq_sum, group_apply, Finset.mul_sum,
    FiniteGreenAlphabetR3.weight, smul_eq_mul, mul_comm]

theorem weight_assemble (a : ∀ _ : O, Fin n →₀ ℕ) :
    Finsupp.weight (FiniteGreenAlphabetR3.weight w n) (assemble n a) =
      ∑ o, w o * (a o).degree := by rw [weight_group]; simp

theorem group_degree_le (hw : ∀ o, 0 < w o) (a : WeightedExponents w n N) (o : O) :
    (group n a.val o).degree ≤ N := by
  have hs : w o * (group n a.val o).degree ≤ ∑ i, w i * (group n a.val i).degree :=
    Finset.single_le_sum (f := fun i => w i * (group n a.val i).degree)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ o)
  rw [← weight_group w n a.val, a.property] at hs
  have ho := hw o
  nlinarith

def flatten (a : ExponentData w n N) : WeightedExponents w n N :=
  ⟨assemble n (fun o => (a.2 o).val), by
    rw [weight_assemble]
    simpa only [(a.2 _).property] using a.1.property⟩

@[simp] theorem flatten_apply (a : ExponentData w n N) (o : O) (j : Fin n) :
    (flatten w n N a).val (o,j) = (a.2 o).val j :=
  assemble_apply n (fun o => (a.2 o).val) o j

theorem group_flatten (a : ExponentData w n N) (o : O) :
    group n (flatten w n N a).val o = (a.2 o).val :=
  group_assemble n (fun o => (a.2 o).val) o

theorem group_flatten_degree (a : ExponentData w n N) (o : O) :
    (group n (flatten w n N a).val o).degree = (a.1.val o).val := by
  rw [group_flatten]
  exact (a.2 o).property

def pattern (hw : ∀ o, 0 < w o) (a : WeightedExponents w n N) : Patterns w N :=
  ⟨fun o => ⟨(group n a.val o).degree, Nat.lt_succ_of_le (group_degree_le w n N hw a o)⟩,
    (weight_group w n a.val).symm.trans a.property⟩

def split (hw : ∀ o, 0 < w o) (a : WeightedExponents w n N) : ExponentData w n N :=
  ⟨pattern w n N hw a, fun o => ⟨group n a.val o, rfl⟩⟩

theorem flatten_split (hw : ∀ o, 0 < w o) (a : WeightedExponents w n N) :
    flatten w n N (split w n N hw a) = a := by
  apply Subtype.ext
  exact assemble_group n a.val

theorem flatten_injective : Function.Injective (flatten w n N) := by
  rintro ⟨k,a⟩ ⟨l,b⟩ hab
  have hkl : k = l := by
    apply Subtype.ext
    funext o
    apply Fin.ext
    have he := congrArg (fun z : WeightedExponents w n N => (group n z.val o).degree) hab
    exact (group_flatten_degree w n N ⟨k,a⟩ o).symm.trans
      (he.trans (group_flatten_degree w n N ⟨l,b⟩ o))
  subst l
  congr 1
  funext o
  apply Subtype.ext
  have he := congrArg (fun z : WeightedExponents w n N => group n z.val o) hab
  exact (group_flatten w n N ⟨k,a⟩ o).symm.trans
    (he.trans (group_flatten w n N ⟨k,b⟩ o))

/-- Actual weighted exponents are exactly the disjoint union of products of
local degree-exponent sets. -/
def exponentEquiv (hw : ∀ o, 0 < w o) : ExponentData w n N ≃ WeightedExponents w n N :=
  Equiv.ofBijective (flatten w n N) ⟨flatten_injective w n N,
    fun a => ⟨split w n N hw a, flatten_split w n N hw a⟩⟩

@[instance_reducible] def weightedExponentsFintype (hw : ∀ o, 0 < w o) : Fintype (WeightedExponents w n N) :=
  Fintype.ofEquiv (ExponentData w n N) (exponentEquiv w n N hw)

theorem group_rename (e : ∀ _ : O, Equiv.Perm (Fin n))
    (a : (O × Fin n) →₀ ℕ) (o : O) :
    group n (a.mapDomain (FiniteGreenAlphabetR3.alphabetPermutation n e)) o =
      (group n a o).mapDomain (e o) := by
  ext j
  simp only [group_apply, Finsupp.mapDomain_equiv_apply,
    FiniteGreenAlphabetR3.alphabetPermutation]
  rfl

theorem group_rename_degree (e : ∀ _ : O, Equiv.Perm (Fin n))
    (a : (O × Fin n) →₀ ℕ) (o : O) :
    (group n (a.mapDomain (FiniteGreenAlphabetR3.alphabetPermutation n e)) o).degree =
      (group n a o).degree := by rw [group_rename, Finsupp.degree_mapDomain]

end Feit.MultialphabetExponentCoordinatesR3
