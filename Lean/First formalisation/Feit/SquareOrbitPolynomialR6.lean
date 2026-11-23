import Feit.MarkedSquareOrbitVectorsR6
import Feit.FiniteSchurAdamsCoordinatesR6

/-! The general polynomial fold for arbitrary partitions on the actual
squared-permutation orbits. Relative Adams degrees come from the proved
cycle geometry; weighted rank doubles exactly. This contains no marked
label, branching coefficient, or ordinary-HC comparison premise. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SquareOrbitPolynomialR6
open BoundedPermutationOrbitsR3 PermutationSquareOrbitsR6
open FinitePointPartitionLabelsR6 PermutationSquareCycleGeometryR6
open MarkedSquareOrbitPolynomialR6 FiniteJacobiTrudiR3 MvPolynomial

variable {X : Type*} [Finite X] (f : Equiv.Perm X)
local instance orbitFintype : Fintype (Orbits f) := Fintype.ofFinite _
local instance squareOrbitFintype : Fintype (Orbits (f^2)) := Fintype.ofFinite _
local instance fiberFintype (o : Orbits f) :
    Fintype {q : Orbits (f^2) // fold f q=o} := Subtype.fintype _

theorem relativeDegree_mul (q : Orbits (f^2)) :
    orbitDegree f (fold f q) * relativeDegree f q = 2*orbitDegree (f^2) q := by
  rcases Nat.even_or_odd (orbitDegree f (fold f q)) with he|ho
  · rw [relativeDegree_even f q he, mul_one, even_fiber_degree f (fold f q) he q rfl]
    exact (Nat.mul_div_cancel' he.two_dvd).symm
  · rw [relativeDegree_odd f q ho, odd_fiber_degree f (fold f q) ho q rfl, Nat.mul_comm]

variable (A : Orbits (f^2) → YoungDiagram)

def lowerRank : ℕ := ∑q : Orbits (f^2), orbitDegree (f^2) q*(A q).card

def localDegree (o : Orbits f) : ℕ :=
  ∑q : {q : Orbits (f^2) // fold f q=o}, relativeDegree f q.val*(A q.val).card

theorem weighted_localDegree :
    (∑o : Orbits f, orbitDegree f o*localDegree f A o) = 2*lowerRank f A := by
  unfold localDegree
  simp_rw [Finset.mul_sum]
  calc
    (∑o : Orbits f, ∑q : {q : Orbits (f^2) // fold f q=o},
      orbitDegree f o*(relativeDegree f q.val*(A q.val).card)) =
        ∑o : Orbits f, ∑q : {q : Orbits (f^2) // fold f q=o},
          2*(orbitDegree (f^2) q.val*(A q.val).card) := by
      apply Finset.sum_congr rfl
      intro o _
      apply Finset.sum_congr rfl
      intro q _
      have hh := relativeDegree_mul f q.val
      rw [q.property] at hh
      rw [← mul_assoc, hh, mul_assoc]
    _ = ∑q : Orbits (f^2), 2*(orbitDegree (f^2) q*(A q).card) := by
      exact Fintype.sum_fiberwise (fold f)
        (fun q => 2*(orbitDegree (f^2) q*(A q).card))
    _ = 2*lowerRank f A := by rw [lowerRank, Finset.mul_sum]

theorem localDegree_le (o : Orbits f) : localDegree f A o ≤ 2*lowerRank f A := by
  calc
    localDegree f A o = 1*localDegree f A o := by simp
    _ ≤ orbitDegree f o*localDegree f A o :=
      Nat.mul_le_mul_right _ (orbitDegree_pos f o)
    _ ≤ ∑t : Orbits f, orbitDegree f t*localDegree f A t :=
      Finset.single_le_sum (f := fun t => orbitDegree f t*localDegree f A t)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)
    _ = 2*lowerRank f A := weighted_localDegree f A

def pattern : MultialphabetExponentCoordinatesR3.Patterns (orbitDegree f) (2*lowerRank f A) :=
  ⟨fun o => ⟨localDegree f A o, Nat.lt_succ_of_le (localDegree_le f A o)⟩,
    weighted_localDegree f A⟩

variable (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ)

def localPolynomial (o : Orbits f) : MvPolynomial (Fin n) R :=
  ∏q : {q : Orbits (f^2) // fold f q=o},
    expand (relativeDegree f q.val) (schur (Fin n) R (A q.val).transpose)

theorem local_homogeneous (o : Orbits f) :
    (localPolynomial f A R n o).IsHomogeneous (localDegree f A o) := by
  apply IsHomogeneous.prod
  intro q _
  simpa only [PartitionShapeEquivalenceR3.card_transpose] using
    FiniteSchurAdamsCoordinatesR6.expand_homogeneous (relativeDegree f q.val)
      (A q.val).transpose.card _
      (MarkedSquareOrbitVectorsR6.schur_homogeneous R n (A q.val).transpose)

theorem local_symmetric (o : Orbits f) : (localPolynomial f A R n o).IsSymmetric := by
  intro e
  unfold localPolynomial
  simp only [map_prod, rename_expand, schur_isSymmetric (Fin n) R _ e]

def localVector (o : Orbits f) : FiniteHomogeneousSymmetricR3.space R n (localDegree f A o) :=
  ⟨localPolynomial f A R n o, local_homogeneous f A R n o, local_symmetric f A R n o⟩

def polynomial : MvPolynomial (Orbits f × Fin n) R :=
  ∏q : Orbits (f^2), rename (fun i : Fin n => (fold f q,i))
    (expand (relativeDegree f q) (schur (Fin n) R (A q).transpose))

theorem polynomial_grouped : polynomial f A R n =
    ∏o : Orbits f, rename (fun i : Fin n => (o,i)) (localPolynomial f A R n o) := by
  unfold polynomial
  rw [← Fintype.prod_fiberwise (fold f)]
  apply Finset.prod_congr rfl
  intro o _
  rw [localPolynomial, map_prod]
  rw [show (Subtype.fintype (fun q : Orbits (f^2) => fold f q=o)) =
    fiberFintype f o from Subsingleton.elim _ _]
  apply Finset.prod_congr rfl
  intro q _
  rw [q.property]

def vector : MultialphabetSymmetricCoordinatesR3.space R (orbitDegree f) n (2*lowerRank f A) :=
  MultialphabetSymmetricProductR3.vector R (orbitDegree f) n (2*lowerRank f A)
    (pattern f A) (localVector f A R n)

theorem vector_val : (vector f A R n).val = polynomial f A R n := by
  rw [vector, MultialphabetSymmetricProductR3.vector_val, polynomial_grouped]
  rfl

end Feit.SquareOrbitPolynomialR6
