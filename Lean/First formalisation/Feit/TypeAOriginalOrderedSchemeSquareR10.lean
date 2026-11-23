import Feit.TypeAOriginalOrderedFrameSquareR10
import Feit.TypeAOriginalLeviProductSquareR9
import Feit.TypeAOrderedPairedConstructorR10
import Feit.TypeAFramedWordLeviR9

/-! WORK ONLY. The SAME original internal and closing frame equations give
the actual product group-scheme square. Local maps are indexed by the target
j, so the wrap correction occurs exactly at target zero. The lower square
uses the original C0-conjugated inclusion of the SAME weight Levi. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOriginalOrderedSchemeSquareR10
open TypeAOriginalOrderedFrameSquareR10 TypeAOrderedFrameReturnR10 CycleFactorReversalR9
open TypeAPrimeGraphWrapChartsR9 MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open SpecialLinearCentralizerSchemeR6

variable (r n : ℕ) (L : Type) [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) (b epsilon : Bool)
  (v E : Equiv.Perm (Fin n)) (C0 Y Ywrap : GeneralLinearGroup (Fin n) L)
  (H : ℕ → GeneralLinearGroup (Fin n) L) (hH0 : H 0=1)
  (hstep : ∀j, Y*matrixAction L (iterateFrobeniusEquiv L p k) b (C0*H j)=
    C0*H (j+1)*permutationUnit L v)
  (hwrap : C0⁻¹*Ywrap*matrixAction L (iterateFrobeniusEquiv L p k)
    (wrapGraph (r+1) b epsilon) (C0*H r)=permutationUnit L (E*(v^r)⁻¹))

local notation "T" => targetInner r (Fin n) L Y Ywrap
local notation "B" => (fun z : Fin (r+1) => arrowGraph r b epsilon (previous r z))
local notation "V" => (fun z : Fin (r+1) => arrowPermutation r v E (previous r z))
local notation "R" => TypeAFramePolynomialConjugationR9.inner
  (Fin (r+1)) (Fin n) L p (fun _=>k) (fun u=>B u) (fun u=>V u)
  (previous r) (fun u=>H (Fin.val u))
local notation "G" => specialGroup L (Fin n) (fun _=>0)
local notation "orig" => (fun z : Fin (r+1) => SpecialLinearCorrectedPrimeSchemeR8.morphism L (Fin n) p k (B z) 1 (T z))
local notation "norm" => (fun z : Fin (r+1) => SpecialLinearCorrectedPrimeSchemeR8.morphism L (Fin n) p k (B z) (V z) (R z))

include hH0 hstep hwrap in
theorem residual (j : Fin (r+1)) :
    C0⁻¹*T j*matrixAction L (iterateFrobeniusEquiv L p k) (B j) C0=
      R j*permutationUnit L (V j) :=
  TypeAOriginalFramePolynomialSquareR10.polynomial_frame_residual
    (Fin n) L p k (B j) (V j) C0 (T j) (H (previous r j).val) (H j.val)
    (TypeAOriginalOrderedFrameSquareR10.adjacent r (Fin n) L p k b epsilon
      v E C0 Y Ywrap H hH0 hstep hwrap j)

include hH0 hstep hwrap in
theorem product_scheme_square :
    HomogeneousQuotientFiniteProductR8.inclusion L (Fin (r+1)) (fun _=>G) (fun _=>G)
      (fun _=>(SpecialLinearInnerSchemeR8.schemeIso L (Fin n) C0).hom) ≫
      HomogeneousQuotientProductNaturalityR8.groupMap L (Fin (r+1)) (fun _=>G) (fun _=>G)
        (previous r) (fun j=>orig j)=
    HomogeneousQuotientProductNaturalityR8.groupMap L (Fin (r+1)) (fun _=>G) (fun _=>G)
      (previous r) (fun j=>norm j) ≫
      HomogeneousQuotientFiniteProductR8.inclusion L (Fin (r+1)) (fun _=>G) (fun _=>G)
        (fun _=>(SpecialLinearInnerSchemeR8.schemeIso L (Fin n) C0).hom) :=
  HomogeneousQuotientProductNaturalityR8.inclusion_square L (Fin (r+1))
    (fun _=>G) (fun _=>G) (fun _=>G) (fun _=>G)
    (fun _=>(SpecialLinearInnerSchemeR8.schemeIso L (Fin n) C0).hom)
    (fun _=>(SpecialLinearInnerSchemeR8.schemeIso L (Fin n) C0).hom)
    (previous r) (fun j=>orig j) (fun j=>norm j)
    (fun j=>TypeAOriginalLeviProductSquareR9.component_scheme_square L (Fin n) p k
      (B j) (V j) C0 (T j) (R j)
      (residual r n L p k b epsilon v E C0 Y Ywrap H hH0 hstep hwrap j))

variable (w : Fin n → ℤ)
  (hv : ∀i j, w (v i)=w (v j) ↔ w i=w j)
  (hE : ∀i j, w (E i)=w (E j) ↔ w i=w j)
  (hH : ∀j, H j ∈ GeneralLinearWeightCentralizerR6.centralizer (Fin n) w L)

include hv hE hH in
theorem inner_mem (j : Fin (r+1)) :
    R j ∈ GeneralLinearWeightCentralizerR6.centralizer (Fin n) w L :=
  TypeAFramedWordLeviR9.inner_mem (Fin n) w L p (Fin (r+1)) (fun _=>k)
    (fun j=>B j) (fun j=>V j) (previous r) (fun j=>H j.val)
    (fun j=>TypeAOrderedPairedConstructorR10.arrow_fibres r n w v E hv hE (previous r j))
    (fun j=>hH j.val) j

local notation "M" => specialGroup L (Fin n) w

/-- This is the concrete lower map at target j, in the original inclusion. -/
def lower (j : Fin (r+1)) : End (M) :=
  TypeAOriginalLeviProductSquareR9.componentLower L (Fin n) p k (B j) (V j)
    C0 (T j) (R j)
    (residual r n L p k b epsilon v E C0 Y Ywrap H hH0 hstep hwrap j) w
    (inner_mem r n L p k b epsilon v E H w hv hE hH j)
    (TypeAOrderedPairedConstructorR10.arrow_fibres r n w v E hv hE (previous r j))

theorem product_lower_square :
    HomogeneousQuotientFiniteProductR8.inclusion L (Fin (r+1)) (fun _=>G) (fun _=>M)
      (fun _=>SpecialLinearConjugateAmbientSchemeR8.inclusion L (Fin n) w C0) ≫
      HomogeneousQuotientProductNaturalityR8.groupMap L (Fin (r+1)) (fun _=>G) (fun _=>G)
        (previous r) (fun j=>orig j)=
    HomogeneousQuotientProductNaturalityR8.groupMap L (Fin (r+1)) (fun _=>M) (fun _=>M)
      (previous r) (lower r n L p k b epsilon v E C0 Y Ywrap H hH0 hstep hwrap w hv hE hH) ≫
      HomogeneousQuotientFiniteProductR8.inclusion L (Fin (r+1)) (fun _=>G) (fun _=>M)
        (fun _=>SpecialLinearConjugateAmbientSchemeR8.inclusion L (Fin n) w C0) :=
  HomogeneousQuotientProductNaturalityR8.inclusion_square L (Fin (r+1))
    (fun _=>G) (fun _=>M) (fun _=>G) (fun _=>M)
    (fun _=>SpecialLinearConjugateAmbientSchemeR8.inclusion L (Fin n) w C0)
    (fun _=>SpecialLinearConjugateAmbientSchemeR8.inclusion L (Fin n) w C0)
    (previous r) (fun j=>orig j)
    (lower r n L p k b epsilon v E C0 Y Ywrap H hH0 hstep hwrap w hv hE hH)
    (fun j=>(TypeAOriginalLeviProductSquareR9.componentLower_square L (Fin n) p k
      (B j) (V j) C0 (T j) (R j)
      (residual r n L p k b epsilon v E C0 Y Ywrap H hH0 hstep hwrap j) w
      (inner_mem r n L p k b epsilon v E H w hv hE hH j)
      (TypeAOrderedPairedConstructorR10.arrow_fibres r n w v E hv hE (previous r j))).symm)

end Feit.TypeAOriginalOrderedSchemeSquareR10
