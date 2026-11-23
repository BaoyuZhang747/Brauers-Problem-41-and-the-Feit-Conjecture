import Feit.MarkedSquareOrbitVectorsR6
import Feit.FiniteSchurDominoMultiplicationR6

/-! The literal linear marked polynomial has two identical outside one-box
products and the actual middle labels. Its genuine weighted Schur coordinate
at the original transposed labels is1. The two-box multiplication rule is
derived through the unique domino path, with only registered universal Pieri
and the original finite-basis inputs explicit. No character comparison occurs. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedLinearOrbitPolynomialR6
open BoundedPermutationOrbitsR3 FinitePointPartitionLabelsR6
open MarkedPointPartitionLabelsR6 MarkedSquareOrbitPolynomialR6
open MarkedSquareOrbitVectorsR6 FiniteSchurDominoMultiplicationR6
open FiniteSchurBranchingInputR6 FiniteSchurTransposeR6
open PartitionShapeEquivalenceR3 YoungDiagramRemovableDominoR6
open FiniteJacobiTrudiR3 MvPolynomial

variable {X : Type*} [Finite X] (f : Equiv.Perm X)
local instance orbitFintype : Fintype (Orbits f) := Fintype.ofFinite _
variable (P : X → YoungDiagram) (hP : ∀x,P (f x)=P x)
  (Λ μ : YoungDiagram) (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ)

def outsideProduct : MvPolynomial (Orbits f × Fin n) R :=
  ∏o : Orbits f, rename (fun j => (o,j))
    (schur (Fin n) R (descend f (outside P Λ) (outside_invariant P Λ f hP) o).transpose)

def foldedProduct : MvPolynomial (Orbits f × Fin n) R :=
  outsideProduct f P hP Λ R n * MarkedSquareOrbitTensorR6.middleProduct f P hP Λ μ R n *
    outsideProduct f P hP Λ R n

def localPolynomial (o : Orbits f) : MvPolynomial (Fin n) R :=
  if descend f P hP o=Λ then (psum (Fin n) R 1)^2*schur (Fin n) R μ.transpose
  else schur (Fin n) R (descend f P hP o).transpose

theorem outside_descend (o : Orbits f) :
    descend f (outside P Λ) (outside_invariant P Λ f hP) o=
      if descend f P hP o=Λ then oneBox else ⊥ := by
  induction o using Quotient.inductionOn with
  | h x => rfl

theorem foldedProduct_eq : foldedProduct f P hP Λ μ R n=
    ∏o : Orbits f, rename (fun j => (o,j)) (localPolynomial f P hP Λ μ R n o) := by
  unfold foldedProduct outsideProduct MarkedSquareOrbitTensorR6.middleProduct
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro o _
  rw [← map_mul,← map_mul,outside_descend f P hP Λ o,
    MarkedSquareOrbitTensorR6.middle_descend f P hP Λ μ o]
  unfold localPolynomial
  by_cases hm : descend f P hP o=Λ
  · simp only [hm,ite_true,oneBox_transpose,schur_oneBox]
    congr 1
    ring
  · have hz : (⊥:YoungDiagram).transpose=⊥ := by ext x; simp
    simp only [if_neg hm,hz,schur_bottom,one_mul,mul_one]

def localVector (hdom : RemovableDomino Λ μ) (o : Orbits f) :
    FiniteHomogeneousSymmetricR3.space R n (descend f P hP o).card :=
  ⟨localPolynomial f P hP Λ μ R n o,by
    change (localPolynomial f P hP Λ μ R n o).IsHomogeneous (descend f P hP o).card ∧
      (localPolynomial f P hP Λ μ R n o).IsSymmetric
    unfold localPolynomial
    split_ifs with hm
    · have hh := ((FiniteNewtonSymmetricVectorsR6.psum_homogeneous R n 1).mul
        (FiniteNewtonSymmetricVectorsR6.psum_homogeneous R n 1)).mul
        (MarkedSquareOrbitVectorsR6.schur_homogeneous R n μ.transpose)
      refine ⟨?_,?_⟩
      · simpa only [← pow_two,card_transpose,Nat.add_comm,hdom.card_add_two,hm] using hh
      · simpa only [pow_two] using ((psum_isSymmetric (Fin n) R 1).mul
          (psum_isSymmetric (Fin n) R 1)).mul (schur_isSymmetric (Fin n) R μ.transpose)
    · exact ⟨by simpa only [card_transpose] using
        MarkedSquareOrbitVectorsR6.schur_homogeneous R n (descend f P hP o).transpose,
        schur_isSymmetric (Fin n) R _⟩⟩

def vector (hdom : RemovableDomino Λ μ) :
    MultialphabetSymmetricCoordinatesR3.space R (orbitDegree f) n (rank f P hP) :=
  MultialphabetSymmetricProductR3.vector R (orbitDegree f) n (rank f P hP)
    (pattern f P hP) (localVector f P hP Λ μ R n hdom)

theorem vector_val (hdom : RemovableDomino Λ μ) :
    (vector f P hP Λ μ R n hdom).val=foldedProduct f P hP Λ μ R n := by
  rw [vector,MultialphabetSymmetricProductR3.vector_val,foldedProduct_eq]
  rfl

variable (hdom : RemovableDomino Λ μ) (hn : rank f P hP≤n)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hpieri : OneBoxPieriInput)

include hpieri in
theorem local_coordinate (o : Orbits f) :
    (schurBasis h hb ht ℚ n (descend f P hP o).card).repr
      (localVector f P hP Λ μ ℚ n hdom o) ((targetIndex f P hP n hn).2 o)=1 := by
  have hd : (descend f P hP o).card≤n := (degree_le_rank f P hP o).trans hn
  let upper : PartitionJordanStringsR3.PartitionOf (descend f P hP o).card :=
    ⟨(descend f P hP o).transpose,card_transpose _⟩
  change (schurBasis h hb ht ℚ n _).repr (localVector f P hP Λ μ ℚ n hdom o)
    ((allEquiv n _ hd).symm upper)=1
  by_cases hm : descend f P hP o=Λ
  · have hdomo : RemovableDomino upper.val μ.transpose := by
      change RemovableDomino (descend f P hP o).transpose μ.transpose
      rw [hm]
      exact hdom.transpose
    exact twoBox_coordinate h hb ht hpieri n _ hd μ.transpose upper hdomo
      (localVector f P hP Λ μ ℚ n hdom o) (by simp [localVector,localPolynomial,hm])
  · exact schur_coordinate h hb ht n _ hd upper
      (localVector f P hP Λ μ ℚ n hdom o) (by simp [localVector,localPolynomial,hm,upper])

include hpieri in
theorem coefficient :
    (MultialphabetSchurBasisR6.basis h hb ht ℚ (orbitDegree f) n (rank f P hP)
      (orbitDegree_pos f)).repr (vector f P hP Λ μ ℚ n hdom) (targetIndex f P hP n hn)=1 := by
  rw [vector]
  change (MultialphabetSchurBasisR6.basis h hb ht ℚ (orbitDegree f) n (rank f P hP)
    (orbitDegree_pos f)).repr
    (MultialphabetSymmetricProductR3.vector ℚ (orbitDegree f) n (rank f P hP)
      (pattern f P hP) (localVector f P hP Λ μ ℚ n hdom))
    ⟨pattern f P hP,(targetIndex f P hP n hn).2⟩=1
  rw [MultialphabetSchurBasisR6.basis_repr_product]
  apply Finset.prod_eq_one
  intro o _
  exact local_coordinate f P hP Λ μ n hdom hn h hb ht hpieri o

end Feit.MarkedLinearOrbitPolynomialR6
