import Feit.MultialphabetSchurBaseChangeR6
import Feit.MarkedSquareOrbitCoefficientR6
import Feit.MarkedSquareOrbitTwistR6
import Feit.FiniteNewtonSymmetricMapR6

/-! The actual marked fold's signed coefficient and twist vanishing over
any characteristic-zero field. Rational branching is transported by literal
coefficient maps; the original odd-orbit transposed-domino leg sign remains
visible. This is a polynomial theorem, not an ordinary HC comparison. -/
noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedSquareOrbitCoefficientFieldR6
open MvPolynomial BoundedPermutationOrbitsR3 FinitePointPartitionLabelsR6
open MarkedSquareOrbitVectorsR6 YoungDiagramRemovableDominoR6 YoungDiagramDominoLegR6
open MultialphabetSymmetricBaseChangeR3
variable {X : Type*} [Finite X] (f : Equiv.Perm X)
local instance orbitFintype : Fintype (Orbits f) := Fintype.ofFinite _
variable (P : X → YoungDiagram) (hP : ∀x,P (f x)=P x)
  (Lambda mu : YoungDiagram) (hdom : RemovableDomino Lambda mu)
  (R : Type*) [Field R] [Algebra ℚ R] (n : ℕ)

theorem map_local (o : Orbits f) :
    MvPolynomial.map (algebraMap ℚ R) (localPolynomial f P hP Lambda mu ℚ n o)=
      localPolynomial f P hP Lambda mu R n o := by
  unfold localPolynomial
  split_ifs <;> simp only [map_mul,map_pow,FiniteJacobiTrudiR3.map_schur,
    psum,map_sum,map_pow,map_X]

theorem map_vector :
    mapCoefficients (algebraMap ℚ R) (vector f P hP Lambda mu ℚ n hdom)=
      vector f P hP Lambda mu R n hdom := by
  apply Subtype.ext
  simp only [mapCoefficients_val,vector,MultialphabetSymmetricProductR3.vector_val,
    map_prod,map_rename]
  apply Finset.prod_congr rfl
  intro o _
  exact congrArg (MvPolynomial.rename (fun j => (o,j))) (map_local f P hP Lambda mu R n o)

variable (hn : rank f P hP≤n)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hpieri : FiniteSchurBranchingInputR6.OneBoxPieriInput)
  (hmn : FiniteSchurBranchingInputR6.TwoHookMurnaghanNakayamaInput)

include hpieri hmn in
theorem coefficient :
    (MultialphabetSchurBasisR6.basis h hb ht R (orbitDegree f) n (rank f P hP)
      (orbitDegree_pos f)).repr (vector f P hP Lambda mu R n hdom) (targetIndex f P hP n hn)=
        ∏o : Orbits f, if descend f P hP o=Lambda ∧ Odd (orbitDegree f o) then
          (-1:R)^leg Lambda.transpose mu.transpose else 1 := by
  rw [← map_vector f P hP Lambda mu hdom R n,
    MultialphabetSchurBaseChangeR6.coefficients_map,
    MarkedSquareOrbitCoefficientR6.coefficient f P hP Lambda mu hdom n hn h hb ht hpieri hmn]
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro o _
  split_ifs <;> simp only [map_pow,map_neg,map_one]

include hpieri hmn in
theorem coefficient_sq :
    ((MultialphabetSchurBasisR6.basis h hb ht R (orbitDegree f) n (rank f P hP)
      (orbitDegree_pos f)).repr (vector f P hP Lambda mu R n hdom)
      (targetIndex f P hP n hn))^2=1 := by
  rw [coefficient f P hP Lambda mu hdom R n hn h hb ht hpieri hmn,← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro o _
  split_ifs
  · exact YoungDiagramDominoLegR6.sign_sq R
  · simp

theorem coefficient_eq_zero (e : Equiv.Perm (Orbits f))
    (he : ∀o,orbitDegree f (e o)=orbitDegree f o)
    (hne : (descend f P hP)∘e.symm≠descend f P hP) :
    (MultialphabetSchurBasisR6.basis h hb ht R (orbitDegree f) n (rank f P hP)
      (orbitDegree_pos f)).repr (vector f P hP Lambda mu R n hdom)
      (MultialphabetPermutationR6.indexMap (orbitDegree f) n (rank f P hP) e he
        (targetIndex f P hP n hn))=0 := by
  rw [← map_vector f P hP Lambda mu hdom R n,
    MultialphabetSchurBaseChangeR6.coefficients_map,
    MarkedSquareOrbitTwistR6.coefficient_eq_zero f P hP Lambda mu hdom n hn h hb ht e he hne,
    map_zero]
end Feit.MarkedSquareOrbitCoefficientFieldR6
