import Feit.SquareOrbitPolynomialR6
import Feit.SourceSquaredTorusPairingR6
import Feit.ScalarOrbitSchurLabelsR6

/-! Arbitrary actual squared-Frobenius scalar labels on the doubled-period
torus. The point map is the literal identity squareEquiv, so its partition
function and rank are preserved. This constructs the general orbit-fold
polynomial without a character or Harish-Chandra comparison assumption. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceSquareOrbitLabelsR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open SourceSquaredTorusPairingR6 FinitePointPartitionLabelsR6
open BoundedPermutationOrbitsR3

variable (L : Type*) [Field L] (φ : MulAut Lˣ) (d : ℕ)
  [Finite (fixedTorus (φ^2) d)] [Finite (fixedTorus φ (2*d))]

local instance oldFintype : Fintype (fixedTorus (φ^2) d) := Fintype.ofFinite _
local instance newFintype : Fintype (fixedTorus φ (2*d)) := Fintype.ofFinite _
local instance orbitFintype :
    Fintype (Orbits ((torusAutomorphism φ (2*d)).toEquiv^2)) := Fintype.ofFinite _

theorem squareEquiv_automorphism (x : fixedTorus (φ^2) d) :
    squareEquiv φ d (torusAutomorphism (φ^2) d x) =
      ((torusAutomorphism φ (2*d)).toEquiv^2) (squareEquiv φ d x) := by
  apply Subtype.ext
  change (φ^2) x.val=φ (φ x.val)
  exact congrArg (fun z : MulAut Lˣ => z x.val) (pow_two φ)

variable (n : ℕ) (lam : ScalarLabels L (φ^2) d n)

def pointPartition (x : fixedTorus φ (2*d)) : YoungDiagram :=
  points (torusAutomorphism (φ^2) d).toEquiv lam ((squareEquiv φ d).symm x)

theorem pointPartition_square (x : fixedTorus φ (2*d)) :
    pointPartition L φ d n lam (((torusAutomorphism φ (2*d)).toEquiv^2) x)=
      pointPartition L φ d n lam x := by
  obtain ⟨y,rfl⟩ := (squareEquiv φ d).surjective x
  rw [← squareEquiv_automorphism]
  simp only [pointPartition,MulEquiv.symm_apply_apply]
  exact points_invariant (torusAutomorphism (φ^2) d).toEquiv lam y

theorem pointPartition_at (x : fixedTorus (φ^2) d) :
    pointPartition L φ d n lam (squareEquiv φ d x)=
      points (torusAutomorphism (φ^2) d).toEquiv lam x := by
  simp only [pointPartition,MulEquiv.symm_apply_apply]

theorem pointPartition_sum :
    (∑x:fixedTorus φ (2*d),(pointPartition L φ d n lam x).card)=n := by
  rw [← Equiv.sum_comp (squareEquiv φ d).toEquiv]
  change (∑x:fixedTorus (φ^2) d,
    (pointPartition L φ d n lam (squareEquiv φ d x)).card)=n
  simp only [pointPartition_at]
  exact points_sum (torusAutomorphism (φ^2) d).toEquiv lam

def orbitPartition : Orbits ((torusAutomorphism φ (2*d)).toEquiv^2) → YoungDiagram :=
  descend _ (pointPartition L φ d n lam) (pointPartition_square L φ d n lam)

theorem orbitPartition_mk (x : fixedTorus φ (2*d)) :
    orbitPartition L φ d n lam (Quotient.mk _ x)=pointPartition L φ d n lam x := rfl

theorem lowerRank_eq :
    SquareOrbitPolynomialR6.lowerRank (torusAutomorphism φ (2*d)).toEquiv
      (orbitPartition L φ d n lam)=n := by
  unfold SquareOrbitPolynomialR6.lowerRank orbitPartition
  rw [descend_weighted_sum,pointPartition_sum]

variable (R : Type*) [CommRing R] [Algebra ℚ R] (N : ℕ)

def vector : MultialphabetSymmetricCoordinatesR3.space R
    (orbitDegree (torusAutomorphism φ (2*d)).toEquiv) N (2*n) :=
  (congrArg (fun r => 2*r) (lowerRank_eq L φ d n lam)) ▸
    SquareOrbitPolynomialR6.vector (torusAutomorphism φ (2*d)).toEquiv
      (orbitPartition L φ d n lam) R N

theorem vector_val : (vector L φ d n lam R N).val =
    SquareOrbitPolynomialR6.polynomial (torusAutomorphism φ (2*d)).toEquiv
      (orbitPartition L φ d n lam) R N := by
  have cast_val (a b : ℕ) (he : a=b)
      (V : MultialphabetSymmetricCoordinatesR3.space R
        (orbitDegree (torusAutomorphism φ (2*d)).toEquiv) N a) :
      (he ▸ V).val=V.val := by
    subst b
    rfl
  unfold vector
  rw [cast_val,SquareOrbitPolynomialR6.vector_val]

end Feit.SourceSquareOrbitLabelsR6
