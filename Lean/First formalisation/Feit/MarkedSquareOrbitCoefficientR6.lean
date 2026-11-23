import Feit.MarkedSquareOrbitVectorsR6
import Feit.FiniteSchurDominoMultiplicationR6

/-! The literal marked square-orbit fold has Schur coefficient of absolute
value one at its original transposed labels. Each odd marked orbit contributes
the actual transposed domino leg sign; even marked or unmarked orbits contribute
one. The full coefficient is derived through the constructed weighted Schur
basis, without a supplied local coefficient or tensor identity. This is a
polynomial conclusion; ordinary Harish--Chandra positivity is separate. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedSquareOrbitCoefficientR6
open BoundedPermutationOrbitsR3 FinitePointPartitionLabelsR6
open MarkedSquareOrbitVectorsR6 FiniteSchurDominoMultiplicationR6
open FiniteSchurBranchingInputR6 FiniteSchurTransposeR6
open PartitionShapeEquivalenceR3 YoungDiagramRemovableDominoR6 YoungDiagramDominoLegR6

variable {X : Type*} [Finite X] (f : Equiv.Perm X)
local instance orbitFintype : Fintype (Orbits f) := Fintype.ofFinite _
variable (P : X → YoungDiagram) (hP : ∀x,P (f x)=P x)
  (Λ μ : YoungDiagram) (hdom : RemovableDomino Λ μ) (n : ℕ) (hn : rank f P hP≤n)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hpieri : OneBoxPieriInput) (hmn : TwoHookMurnaghanNakayamaInput)

include hpieri hmn

theorem local_coordinate (o : Orbits f) :
    (schurBasis h hb ht ℚ n (descend f P hP o).card).repr
      (localVector f P hP Λ μ ℚ n hdom o) ((targetIndex f P hP n hn).2 o)=
      if descend f P hP o=Λ ∧ Odd (orbitDegree f o) then
        (-1:ℚ)^leg Λ.transpose μ.transpose else 1 := by
  have hd : (descend f P hP o).card≤n := (degree_le_rank f P hP o).trans hn
  let upper : PartitionJordanStringsR3.PartitionOf (descend f P hP o).card :=
    ⟨(descend f P hP o).transpose,card_transpose _⟩
  change (schurBasis h hb ht ℚ n _).repr (localVector f P hP Λ μ ℚ n hdom o)
    ((allEquiv n _ hd).symm upper)=_
  by_cases hm : descend f P hP o=Λ
  · have hdomo : RemovableDomino upper.val μ.transpose := by
      change RemovableDomino (descend f P hP o).transpose μ.transpose
      rw [hm]
      exact hdom.transpose
    by_cases ho : Odd (orbitDegree f o)
    · rw [if_pos ⟨hm,ho⟩]
      have hc := twoHook_coordinate h hb ht hmn n _ hd μ.transpose upper hdomo
        (localVector f P hP Λ μ ℚ n hdom o) (by simp [localVector,localPolynomial,hm,ho])
      simpa only [upper,hm] using hc
    · rw [if_neg (by simp [ho])]
      exact twoBox_coordinate h hb ht hpieri n _ hd μ.transpose upper hdomo
        (localVector f P hP Λ μ ℚ n hdom o) (by simp [localVector,localPolynomial,hm,ho])
  · rw [if_neg (by simp [hm])]
    exact schur_coordinate h hb ht n _ hd upper
      (localVector f P hP Λ μ ℚ n hdom o) (by simp [localVector,localPolynomial,hm,upper])

theorem coefficient :
    (MultialphabetSchurBasisR6.basis h hb ht ℚ (orbitDegree f) n (rank f P hP)
      (orbitDegree_pos f)).repr (vector f P hP Λ μ ℚ n hdom) (targetIndex f P hP n hn)=
      ∏o : Orbits f, if descend f P hP o=Λ ∧ Odd (orbitDegree f o) then
        (-1:ℚ)^leg Λ.transpose μ.transpose else 1 := by
  rw [vector]
  change (MultialphabetSchurBasisR6.basis h hb ht ℚ (orbitDegree f) n (rank f P hP)
    (orbitDegree_pos f)).repr
    (MultialphabetSymmetricProductR3.vector ℚ (orbitDegree f) n (rank f P hP)
      (pattern f P hP) (localVector f P hP Λ μ ℚ n hdom))
    ⟨pattern f P hP,(targetIndex f P hP n hn).2⟩=_
  rw [MultialphabetSchurBasisR6.basis_repr_product]
  apply Finset.prod_congr rfl
  intro o _
  exact local_coordinate f P hP Λ μ hdom n hn h hb ht hpieri hmn o

theorem coefficient_sq :
    ((MultialphabetSchurBasisR6.basis h hb ht ℚ (orbitDegree f) n (rank f P hP)
      (orbitDegree_pos f)).repr (vector f P hP Λ μ ℚ n hdom) (targetIndex f P hP n hn))^2=1 := by
  rw [coefficient f P hP Λ μ hdom n hn h hb ht hpieri hmn,← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro o _
  split_ifs
  · exact sign_sq ℚ
  · simp

theorem coefficient_eq_one_or_neg_one :
    (MultialphabetSchurBasisR6.basis h hb ht ℚ (orbitDegree f) n (rank f P hP)
      (orbitDegree_pos f)).repr (vector f P hP Λ μ ℚ n hdom) (targetIndex f P hP n hn)=1 ∨
    (MultialphabetSchurBasisR6.basis h hb ht ℚ (orbitDegree f) n (rank f P hP)
      (orbitDegree_pos f)).repr (vector f P hP Λ μ ℚ n hdom) (targetIndex f P hP n hn)= -1 :=
  sq_eq_one_iff.mp (coefficient_sq f P hP Λ μ hdom n hn h hb ht hpieri hmn)

end Feit.MarkedSquareOrbitCoefficientR6
