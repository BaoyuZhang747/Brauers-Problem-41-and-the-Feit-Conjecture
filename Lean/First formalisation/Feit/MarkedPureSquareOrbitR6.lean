import Feit.SquareOrbitPolynomialR6
import Feit.MarkedSquareOrbitCoefficientR6

/-! With literal middle rank zero, the marked square-orbit polynomial is
the actual general pure fold. Empty middle factors and the weighted rank
comparison are derived, so both constructed vectors agree after the exact
degree cast. This uses no Harish--Chandra identity or branching input. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedPureSquareOrbitR6
open BoundedPermutationOrbitsR3 FinitePointPartitionLabelsR6
open MarkedPointPartitionLabelsR6 MarkedSquareOrbitVectorsR6
open YoungDiagramRemovableDominoR6

variable {X : Type*} [Finite X] (f : Equiv.Perm X)
local instance pointFintype : Fintype X := Fintype.ofFinite _
local instance orbitFintype : Fintype (Orbits f) := Fintype.ofFinite _
local instance squareFintype : Fintype (Orbits (f^2)) := Fintype.ofFinite _

variable (P : X → YoungDiagram) (hP : ∀x,P (f x)=P x) (Lambda mu : YoungDiagram)
  (hzero : MarkedPointPartitionLabelsR6.middleRank P Lambda mu=0)

include hzero in
theorem middle_eq_bot (x : X) : middle P Lambda mu x=⊥ := by
  apply (MatrixPrimarySupportR3.diagram_card_eq_zero _).mp
  have hle : (middle P Lambda mu x).card ≤ MarkedPointPartitionLabelsR6.middleRank P Lambda mu :=
    Finset.single_le_sum (f := fun y => (middle P Lambda mu y).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  omega

include hzero in
theorem middle_descend_eq_bot (o : Orbits f) :
    descend f (middle P Lambda mu) (middle_invariant P Lambda mu f hP) o=⊥ := by
  induction o using Quotient.inductionOn with
  | h x => exact middle_eq_bot P Lambda mu hzero x

def outsideOrbit : Orbits (f^2) → YoungDiagram :=
  descend (f^2) (outside P Lambda) (outside_square_invariant P Lambda f hP)

include hzero in
theorem rank_eq_two_lowerRank (hdom : RemovableDomino Lambda mu) :
    rank f P hP=2*SquareOrbitPolynomialR6.lowerRank f (outsideOrbit f P hP Lambda) := by
  unfold rank SquareOrbitPolynomialR6.lowerRank outsideOrbit
  rw [descend_weighted_sum,descend_weighted_sum,
    MarkedPointPartitionLabelsR6.rank_balance P Lambda mu hdom,hzero,add_zero]
  rfl

variable (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ)

include hzero in
theorem middleProduct_eq_one : MarkedSquareOrbitTensorR6.middleProduct f P hP Lambda mu R n=1 := by
  unfold MarkedSquareOrbitTensorR6.middleProduct
  apply Finset.prod_eq_one
  intro o _
  rw [middle_descend_eq_bot f P hP Lambda mu hzero o]
  simp only [show (⊥ : YoungDiagram).transpose=⊥ from rfl,
    MarkedSquareOrbitPolynomialR6.schur_bottom,map_one]

include hzero in
theorem polynomial_eq : SquareOrbitPolynomialR6.polynomial f (outsideOrbit f P hP Lambda) R n=
    MarkedSquareOrbitTensorR6.foldedProduct f P hP Lambda mu R n := by
  rw [MarkedSquareOrbitTensorR6.foldedProduct,middleProduct_eq_one f P hP Lambda mu hzero R n,mul_one]
  rfl

include hzero in
theorem vector_eq (hdom : RemovableDomino Lambda mu) :
    (rank_eq_two_lowerRank f P hP Lambda mu hzero hdom).symm ▸
      SquareOrbitPolynomialR6.vector f (outsideOrbit f P hP Lambda) R n =
        MarkedSquareOrbitVectorsR6.vector f P hP Lambda mu R n hdom := by
  have cast_val (a b : ℕ) (he : a=b)
      (V : MultialphabetSymmetricCoordinatesR3.space R (orbitDegree f) n a) :
      (he ▸ V).val=V.val := by
    subst b
    rfl
  apply Subtype.ext
  rw [cast_val,SquareOrbitPolynomialR6.vector_val,MarkedSquareOrbitVectorsR6.vector_val]
  exact polynomial_eq f P hP Lambda mu hzero R n

end Feit.MarkedPureSquareOrbitR6
