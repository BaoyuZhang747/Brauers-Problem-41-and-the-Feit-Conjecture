import Feit.TwoAlphabetNewtonTensorR6
import Feit.MultialphabetInjectedProductR6
import Feit.FiniteNewtonSymmetricVectorsR6

/-! The exact finite monomial expansion of a homogeneous formal two-alphabet
polynomial lifts to actual homogeneous symmetric tensor vectors. Every
degree allocation is constructed from its monomial. Selecting the actual
scalar-fiber pattern discards precisely the other components. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TwoAlphabetTensorVectorsR6
open MvPolynomial TwoAlphabetNewtonTensorR6 FiniteHomogeneousSymmetricR3
open FiniteNewtonSymmetricVectorsR6 MultialphabetInjectedProductR6
open MultialphabetExponentCoordinatesR3 MultialphabetPatternProjectionR6

variable (R : Type*) [CommRing R] [Algebra ℚ R] (n D : ℕ) (ε : Bool → Fin D → R)

def localVector (m : (Bool × Fin D) →₀ ℕ) (b : Bool) : space R n (localDegree D m b) :=
  ⟨localMonomial R n D ε m b, by
    constructor
    · unfold localMonomial localDegree
      apply IsHomogeneous.prod
      intro i _
      rw [smul_eq_C_mul]
      simpa only [mul_comm] using ((psum_homogeneous R n (i.val+1)).C_mul (ε b i)).pow (m (b,i))
    · intro e
      simp only [localMonomial, map_prod, map_pow, map_smul, rename_psum]⟩

abbrev Support (P : MvPolynomial (Bool × Fin D) R) := {m // m ∈ P.support}

variable {O : Type*} [Fintype O] [DecidableEq O]
  (w : O → ℕ) (N : ℕ) (j : Bool → O) (hj : Function.Injective j)
  (hwj : ∀ b, w (j b) = 1)
  (P : MvPolynomial (Bool × Fin D) R)
  (hP : P.IsWeightedHomogeneous (fun i => i.2.val+1) N)

include hP in
omit [Algebra ℚ R] in
theorem degree_bound (m : Support R D P) (b : Bool) : localDegree D m.val b ≤ N := by
  rw [← support_total_degree R P hP m.val m.property]
  exact Finset.single_le_sum (fun b _ => Nat.zero_le (localDegree D m.val b)) (Finset.mem_univ b)

include hwj hP in
omit [Algebra ℚ R] [Fintype O] [DecidableEq O] in
theorem degree_total (m : Support R D P) : (∑ b, w (j b)*localDegree D m.val b) = N := by
  simp only [hwj, one_mul]
  exact support_total_degree R P hP m.val m.property

def tensorVector (m : Support R D P) : MultialphabetSymmetricCoordinatesR3.space R w n N :=
  MultialphabetInjectedProductR6.product w n N j hj (localDegree D m.val)
    (degree_bound R D N P hP m) (degree_total R D w N j hwj P hP m) R
    (localVector R n D ε m.val)

theorem tensorVector_val (m : Support R D P) :
    (tensorVector R n D ε w N j hj hwj P hP m).val =
      ∏ b, rename (fun k => (j b,k)) (localMonomial R n D ε m.val b) :=
  MultialphabetInjectedProductR6.product_val w n N j hj (localDegree D m.val)
    (degree_bound R D N P hP m) (degree_total R D w N j hwj P hP m) R
    (localVector R n D ε m.val)

def numeratorVector : MultialphabetSymmetricCoordinatesR3.space R w n N :=
  ∑ m : Support R D P, coeff m.val P • tensorVector R n D ε w N j hj hwj P hP m

theorem numeratorVector_val :
    (numeratorVector R n D ε w N j hj hwj P hP).val = substitution R n D j ε P := by
  rw [substitution_expansion]
  simp only [numeratorVector, Submodule.coe_sum, Submodule.coe_smul, tensorVector_val]
  exact Finset.sum_coe_sort P.support (fun m : (Bool × Fin D) →₀ ℕ =>
    coeff m P • ∏ b : Bool, rename (fun k => (j b,k)) (localMonomial R n D ε m b))

def monomialPattern (m : Support R D P) : Patterns w N :=
  pattern w N j hj (localDegree D m.val) (degree_bound R D N P hP m)
    (degree_total R D w N j hwj P hP m)

theorem select_tensorVector (hw : ∀ o, 0 < w o) (k : Patterns w N) (m : Support R D P) :
    select R w n N k (tensorVector R n D ε w N j hj hwj P hP m) =
      if monomialPattern R D w N j hj hwj P hP m = k then
        tensorVector R n D ε w N j hj hwj P hP m else 0 :=
  select_product w n N j hj (localDegree D m.val) (degree_bound R D N P hP m)
    (degree_total R D w N j hwj P hP m) R (localVector R n D ε m.val) hw k

theorem select_numeratorVector (hw : ∀ o, 0 < w o) (k : Patterns w N) :
    select R w n N k (numeratorVector R n D ε w N j hj hwj P hP) =
      ∑ m : Support R D P, coeff m.val P •
        (if monomialPattern R D w N j hj hwj P hP m = k then
          tensorVector R n D ε w N j hj hwj P hP m else 0) := by
  change selectLinear R w n N hw k
    (∑ m : Support R D P, coeff m.val P • tensorVector R n D ε w N j hj hwj P hP m) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [map_smul]
  exact congrArg (fun v => coeff m.val P • v)
    (select_tensorVector R n D ε w N j hj hwj P hP hw k m)

end Feit.TwoAlphabetTensorVectorsR6
