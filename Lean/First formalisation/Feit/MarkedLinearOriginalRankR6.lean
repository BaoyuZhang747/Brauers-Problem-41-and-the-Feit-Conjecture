import Feit.MarkedLinearNewtonExpansionR6
import Feit.ScalarOrbitSchurLabelsR6
import Feit.MarkedLinearOrbitTwistR6

/-! Preserve the literal original label rank in the marked Schur expansion.
The full point-orbit weighted rank is proved equal to the given scalar-label
rank; the resulting cast changes no polynomial or original character label. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedLinearOriginalRankR6
open BoundedPermutationOrbitsR3 FinitePointPartitionLabelsR6
open MarkedSquareOrbitVectorsR6 MultialphabetSchurBasisR6
open YoungDiagramRemovableDominoR6

def castIndex {O : Type*} [Fintype O] (w : O → ℕ) (n : ℕ) {r s : ℕ}
    (e : r=s) (i : Index w n r) : Index w n s := e ▸ i

def castVector {O R : Type*} [Fintype O] [CommRing R] (w : O → ℕ) (n : ℕ)
    {r s : ℕ} (e : r=s) (v : MultialphabetSymmetricCoordinatesR3.space R w n r) :
    MultialphabetSymmetricCoordinatesR3.space R w n s := e ▸ v

theorem castVector_val {O R : Type*} [Fintype O] [CommRing R] (w : O → ℕ) (n : ℕ)
    {r s : ℕ} (e : r=s) (v : MultialphabetSymmetricCoordinatesR3.space R w n r) :
    (castVector w n e v).val=v.val := by cases e; rfl

variable {X : Type*} [Finite X] (f : Equiv.Perm X)
local instance orbitFintype : Fintype (Orbits f) := Fintype.ofFinite _

theorem rank_points (N : ℕ) (lam : Labels f N) :
    rank f (points f lam) (points_invariant f lam)=N := by
  unfold rank
  rw [descend_weighted_sum,points_sum]

variable (P : X → YoungDiagram) (hP : ∀x,P (f x)=P x)
  (Λ μ : YoungDiagram) (hdom : RemovableDomino Λ μ) (n N : ℕ)
  (hN : rank f P hP=N) (hn : N≤n)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)

def vector : MultialphabetSymmetricCoordinatesR3.space ℚ (orbitDegree f) n N :=
  castVector (orbitDegree f) n hN (MarkedLinearOrbitPolynomialR6.vector f P hP Λ μ ℚ n hdom)

def target : Index (orbitDegree f) n N :=
  castIndex (orbitDegree f) n hN (targetIndex f P hP n (hN.le.trans hn))

theorem coefficient (hpieri : FiniteSchurBranchingInputR6.OneBoxPieriInput) :
    (basis h hb ht ℚ (orbitDegree f) n N (orbitDegree_pos f)).repr
      (vector f P hP Λ μ hdom n N hN) (target f P hP n N hN hn)=1 := by
  subst N
  exact MarkedLinearOrbitPolynomialR6.coefficient f P hP Λ μ n hdom hn h hb ht hpieri

theorem coefficient_eq_zero (e : Equiv.Perm (Orbits f))
    (he : ∀o,orbitDegree f (e o)=orbitDegree f o)
    (hne : (descend f P hP)∘e.symm≠descend f P hP) :
    (basis h hb ht ℚ (orbitDegree f) n N (orbitDegree_pos f)).repr
      (vector f P hP Λ μ hdom n N hN)
      (MultialphabetPermutationR6.indexMap (orbitDegree f) n N e he (target f P hP n N hN hn))=0 := by
  subst N
  exact MarkedLinearOrbitTwistR6.coefficient_eq_zero f P hP Λ μ hdom n hn h hb ht e he hne

theorem target_label (o : BoundedOrbits f N) :
    (ScalarOrbitSchurLabelsR6.ofIndex f n N (target f P hP n N hN hn)).val o =
      descend f P hP o.val := by
  subst N
  exact ScalarOrbitSchurLabelsR6.ofIndex_target f P hP n hn o

variable {A : Type*} [CommRing A] [Algebra ℚ A] (Q : Orbits f → ℕ → A)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)

include homega hdual hn in
theorem expansion : MarkedLinearNewtonExpansionR6.newtonProduct f P hP Λ μ Q =
    ∑i : Index (orbitDegree f) n N,
      (basis h hb ht ℚ (orbitDegree f) n N (orbitDegree_pos f)).repr
        (vector f P hP Λ μ hdom n N hN) i •
      ∏o,FiniteNewtonDeterminantR3.diagramExpression (Q o) (PartitionShapeEquivalenceR3.diagram (i.2 o)) := by
  subst N
  exact MarkedLinearNewtonExpansionR6.expansion h hb ht homega hdual f P hP Λ μ hdom n hn Q

end Feit.MarkedLinearOriginalRankR6
