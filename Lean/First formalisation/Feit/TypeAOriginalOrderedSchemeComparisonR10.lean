import Feit.TypeAOriginalOrderedSchemeSquareR10

/-! WORK ONLY. A compact conclusion records the actual original ambient
scheme square and the SAME-Levi lower map, including its points on every
coefficient algebra. The conclusion is constructed from the original frame
equations; it is not a hypothesis asserting source applicability. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOriginalOrderedSchemeComparisonR10
open TypeAOriginalOrderedFrameSquareR10 TypeAOrderedFrameReturnR10 CycleFactorReversalR9
open TypeAPrimeGraphWrapChartsR9 MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open SpecialLinearCentralizerSchemeR6

variable (r n : ℕ) (L : Type) [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) (b epsilon : Bool)
  (v E : Equiv.Perm (Fin n)) (C0 Y Ywrap : GeneralLinearGroup (Fin n) L)
  (H : ℕ → GeneralLinearGroup (Fin n) L) (w : Fin n → ℤ)

local notation "T" => targetInner r (Fin n) L Y Ywrap
local notation "B" => (fun z : Fin (r+1) => arrowGraph r b epsilon (previous r z))
local notation "V" => (fun z : Fin (r+1) => arrowPermutation r v E (previous r z))
local notation "R" => TypeAFramePolynomialConjugationR9.inner
  (Fin (r+1)) (Fin n) L p (fun _=>k) (fun u=>B u) (fun u=>V u)
  (previous r) (fun u=>H (Fin.val u))
local notation "G" => specialGroup L (Fin n) (fun _=>0)
local notation "M" => specialGroup L (Fin n) w
local notation "orig" => (fun z : Fin (r+1) => SpecialLinearCorrectedPrimeSchemeR8.morphism L (Fin n) p k (B z) 1 (T z))
local notation "norm" => (fun z : Fin (r+1) => SpecialLinearCorrectedPrimeSchemeR8.morphism L (Fin n) p k (B z) (V z) (R z))

/-- Both diagram equalities and the concrete lower-point formula are conclusions. -/
def Comparison : Prop :=
  (HomogeneousQuotientFiniteProductR8.inclusion L (Fin (r+1)) (fun _=>G) (fun _=>G)
      (fun _=>(SpecialLinearInnerSchemeR8.schemeIso L (Fin n) C0).hom) ≫
    HomogeneousQuotientProductNaturalityR8.groupMap L (Fin (r+1)) (fun _=>G) (fun _=>G)
      (previous r) (fun j=>orig j)=
   HomogeneousQuotientProductNaturalityR8.groupMap L (Fin (r+1)) (fun _=>G) (fun _=>G)
      (previous r) (fun j=>norm j) ≫
    HomogeneousQuotientFiniteProductR8.inclusion L (Fin (r+1)) (fun _=>G) (fun _=>G)
      (fun _=>(SpecialLinearInnerSchemeR8.schemeIso L (Fin n) C0).hom)) ∧
  ∃ lower : Fin (r+1) → End (M),
    (∀(j : Fin (r+1)) (A : CommAlgCat L)
      (x : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (M).X),
      (pointEquiv L (Fin n) w A (x ≫ (lower j).hom.hom)).val=
        SpecialLinearConjugateCoordinatesR7.conjugation (Fin n) A
          (GeneralLinearInnerSchemeR7.baseMatrix L (Fin n) (R j) A)
          (SpecialLinearFrobeniusConjugacySchemeR8.operation L (Fin n) p k (B j) A
            (V j) (pointEquiv L (Fin n) w A x).val)) ∧
    HomogeneousQuotientFiniteProductR8.inclusion L (Fin (r+1)) (fun _=>G) (fun _=>M)
      (fun _=>SpecialLinearConjugateAmbientSchemeR8.inclusion L (Fin n) w C0) ≫
      HomogeneousQuotientProductNaturalityR8.groupMap L (Fin (r+1)) (fun _=>G) (fun _=>G)
        (previous r) (fun j=>orig j)=
    HomogeneousQuotientProductNaturalityR8.groupMap L (Fin (r+1)) (fun _=>M) (fun _=>M)
      (previous r) lower ≫
      HomogeneousQuotientFiniteProductR8.inclusion L (Fin (r+1)) (fun _=>G) (fun _=>M)
        (fun _=>SpecialLinearConjugateAmbientSchemeR8.inclusion L (Fin n) w C0)

variable (hH0 : H 0=1)
  (hstep : ∀j, Y*matrixAction L (iterateFrobeniusEquiv L p k) b (C0*H j)=
    C0*H (j+1)*permutationUnit L v)
  (hwrap : C0⁻¹*Ywrap*matrixAction L (iterateFrobeniusEquiv L p k)
    (wrapGraph (r+1) b epsilon) (C0*H r)=permutationUnit L (E*(v^r)⁻¹))
  (hv : ∀i j, w (v i)=w (v j) ↔ w i=w j)
  (hE : ∀i j, w (E i)=w (E j) ↔ w i=w j)
  (hH : ∀j, H j ∈ GeneralLinearWeightCentralizerR6.centralizer (Fin n) w L)

include hH0 hstep hwrap hv hE hH in
theorem comparison : Comparison r n L p k b epsilon v E C0 Y Ywrap H w := by
  refine ⟨TypeAOriginalOrderedSchemeSquareR10.product_scheme_square
    r n L p k b epsilon v E C0 Y Ywrap H hH0 hstep hwrap, ?_⟩
  refine ⟨TypeAOriginalOrderedSchemeSquareR10.lower r n L p k b epsilon v E C0 Y Ywrap
    H hH0 hstep hwrap w hv hE hH, ?_, ?_⟩
  · intro j A x
    exact TypeAOriginalLeviProductSquareR9.componentLower_point L (Fin n) p k (B j) (V j)
      C0 (T j) (R j)
      (TypeAOriginalOrderedSchemeSquareR10.residual r n L p k b epsilon v E C0 Y Ywrap
        H hH0 hstep hwrap j) w
      (TypeAOriginalOrderedSchemeSquareR10.inner_mem r n L p k b epsilon v E H w hv hE hH j)
      (TypeAOrderedPairedConstructorR10.arrow_fibres r n w v E hv hE (previous r j)) A x
  · exact TypeAOriginalOrderedSchemeSquareR10.product_lower_square r n L p k b epsilon v E
      C0 Y Ywrap H hH0 hstep hwrap w hv hE hH

end Feit.TypeAOriginalOrderedSchemeComparisonR10
