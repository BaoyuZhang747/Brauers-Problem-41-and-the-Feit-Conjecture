import Feit.SourceUnequalWeightedAllocationR6
import Feit.StaircaseNewtonAllocationCoordinatesR6

/-! Actual Hall--Littlewood coordinates of every contained residual allocation
on the original unequal same-psi label. The literal remaining covector and
its degree are constructed, and dominance excludes all other allocations.
At the survivor, the actual Schur Adams product has coefficient one. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUnequalAllocationCoordinatesR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteSourceTwoColourTorusR6 OrdinaryUniformRootCosetR6
open StaircaseYoungDiagramsR2 FiniteDualSupportAdamsR6
open WeightedStaircaseAllocationR6 SourceUnequalDualSupportR6
open SourceUnequalAllocationShapesR6 SourceUnequalWeightedAllocationR6
open FiniteHomogeneousSymmetricR3 FiniteShapeDominanceR3
open FiniteSchurMonomialSupportR6 PartitionShapeEquivalenceR3
open StaircaseAllocationCoordinatesR6
open HallLittlewoodFractionR3 HallLittlewoodIntegralBasisInputR3
open HallLittlewoodSchurTriangularityR3 SchurMonomialTriangularityInputR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀x,φ x=x^Q) (hQ : (Q:L)=0)
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p)
  (lam : Lˣ) (hstable : Stable φ k lam) (a b : ℕ) (ha : 0<a) (hb : 0<b)
  [Finite (fixedTorus φ (rank k a b).factorial)]

local notation "N" => rank k a b
local notation "ξ" => dualLabel F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb
local notation "O" => Support φ (Nat.factorial N) N ξ
local notation "w" => supportDegree φ (Nat.factorial N) N ξ
local notation "S" => survivor F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb
local notation "hS" => survivor_le F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb

def targetShape (hab : b<a) (n : ℕ) (hn : a≤n)
    (σ : O → YoungDiagram) (hσ : ∀o,σ o≤(ξ).val o.val)
    (hbudget : (∑o,w o*removed ((ξ).val o.val) (σ o))=k) :
    Shapes n (∑o,w o*(σ o).transpose.card) := by
  exact (degree_eq_survivor F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab σ hσ hbudget).symm ▸
    weightedShape w (fun o => (S o).transpose.card)
      (fun o => transposeShape (S o) ((hS o).trans
        (label_le_large F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab o)) hn)

theorem targetShape_diagram (hab : b<a) (n : ℕ) (hn : a≤n)
    (σ : O → YoungDiagram) (hσ : ∀o,σ o≤(ξ).val o.val)
    (hbudget : (∑o,w o*removed ((ξ).val o.val) (σ o))=k) :
    diagram (targetShape F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hn σ hσ hbudget)=
      largePartition k a b := by
  unfold targetShape
  rw [diagram_cast]
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [YoungDiagram.mem_iff_lt_rowLen,YoungDiagram.mem_iff_lt_rowLen,weighted_diagram_rowLen]
  simp only [transposeShape_diagram]
  have hr := congrFun (survivor_rows F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab) i
  change (j<weightedTranspose w S i) ↔ _
  rw [hr]

def coefficient (hab : b<a) (n : ℕ) (hn : a≤n)
    (σ : O → YoungDiagram) (hσ : ∀o,σ o≤(ξ).val o.val)
    (hbudget : (∑o,w o*removed ((ξ).val o.val) (σ o))=k)
    (R : Type*) [CommRing R] (h : NormalizationDivisibilityInput) (hB : IntegralBasisInput h)
    (f : Coeff →+* R) : R :=
  (SpecializedHallLittlewoodBasisR3.basis h hB f n (∑o,w o*(σ o).transpose.card)).repr
    (FiniteSchurAdamsCoordinatesR6.productVector R w (fun o => (σ o).transpose.card)
      (fun o => transposeShape (σ o) ((hσ o).trans
        (label_le_large F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab o)) hn))
    (targetShape F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hn σ hσ hbudget)

theorem coefficient_eq_zero (hab : b<a) (n : ℕ) (hn : a≤n)
    (σ : O → YoungDiagram) (hσ : ∀o,σ o≤(ξ).val o.val)
    (hbudget : (∑o,w o*removed ((ξ).val o.val) (σ o))=k)
    (R : Type*) [CommRing R] (h : NormalizationDivisibilityInput) (hB : IntegralBasisInput h)
    (ht : SchurTriangularityInput h) (hm : SchurMonomialTriangularityInput)
    (f : Coeff →+* R) (hne : σ≠S) :
    coefficient F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hn
      σ hσ hbudget R h hB f=0 := by
  apply FiniteSchurAdamsCoordinatesR6.coefficient_eq_zero R w _ _ h hB ht hm f
  intro hd
  rw [dominates_diagram_iff,targetShape_diagram] at hd
  have hr : (diagram (weightedShape w (fun o => (σ o).transpose.card)
      (fun o => transposeShape (σ o) ((hσ o).trans
        (label_le_large F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab o)) hn))).rowLen=
        weightedTranspose w σ := by
    funext i
    rw [weighted_diagram_rowLen]
    simp only [transposeShape_diagram,weightedTranspose]
  rw [hr] at hd
  exact hne (full_allocation F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab
    σ hσ hbudget hd)

theorem coefficient_eq_one (hab : b<a) (n : ℕ) (hn : a≤n)
    (σ : O → YoungDiagram) (hσ : ∀o,σ o≤(ξ).val o.val)
    (hbudget : (∑o,w o*removed ((ξ).val o.val) (σ o))=k)
    (R : Type*) [CommRing R] (h : NormalizationDivisibilityInput) (hB : IntegralBasisInput h)
    (ht : SchurTriangularityInput h) (hm : SchurMonomialTriangularityInput)
    (f : Coeff →+* R) (he : σ=S) :
    coefficient F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hn
      σ hσ hbudget R h hB f=1 := by
  unfold coefficient
  have heq : targetShape F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hn σ hσ hbudget=
      weightedShape w (fun o => (σ o).transpose.card)
        (fun o => transposeShape (σ o) ((hσ o).trans
          (label_le_large F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab o)) hn) := by
    subst σ
    rfl
  rw [heq]
  exact FiniteSchurAdamsCoordinatesR6.coefficient_top R w _ _ h hB ht hm f
    (fun o => (supportDegree_pos φ (N).factorial N ξ o).ne')

end Feit.SourceUnequalAllocationCoordinatesR6
