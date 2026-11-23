import Feit.TypeANativeConjugateFixedR10
import Feit.TypeAOriginalOrderedSchemeSquareR10

/-! The SAME native matrix datum and original source frames produce the
actual C0-conjugation fixed-group equivalence. The residual equations are
derived from the internal/wrap frame equations; no comparison map is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOrderedNativeSkewFixedR10
open PairedCyclicProductToralDomainR9 TypeAProductSpecialPointsR10
open TypeAOrderedFrameReturnR10 TypeAOriginalOrderedFrameSquareR10
open TypeAPrimeGraphWrapChartsR9 StandardUnitaryMatrixActionsR7
open MatrixPermutationConjugationR3 GroupSchemeProductNormalizerR8
attribute [local instance] TypeAProductSpecialPointsR10.overFiniteLimits
  TypeAProductSpecialPointsR10.groupFiniteLimits
variable (L : Type) [Field L] [IsAlgClosed L] (p : ℕ) [Fact p.Prime] [CharP L p]
  (r n : ℕ) (hn : 0<n) (k : ℕ) (hk : 0<k) (b epsilon : Bool)
  (v E : Equiv.Perm (Fin n)) (w : Fin n→ℤ)
  (C0 Y : GeneralLinearGroup (Fin n) L) (H : ℕ→GeneralLinearGroup (Fin n) L)
  (hH0 : H 0=1)
  (hstep : ∀j,Y*matrixAction L (iterateFrobeniusEquiv L p k) b (C0*H j)=
    C0*H (j+1)*permutationUnit L v)
  (hwrap : C0⁻¹*wrapInner (Fin n) L p k (r+1) b epsilon Y*
    matrixAction L (iterateFrobeniusEquiv L p k) (wrapGraph (r+1) b epsilon) (C0*H r)=
      permutationUnit L (E*(v^r)⁻¹))
  (D : WordDatum L p r n)
  (hD : D.toMatrixData=TypeANormalizedPairedMatrixR10.matrixData L p r n hn k hk
    (arrowGraph r b epsilon) (arrowPermutation r v E) (fun j=>H j.val) w)
local notation "s" => Equiv.symm (next r)
local notation "T" => targetInner r (Fin n) L Y (wrapInner (Fin n) L p k (r+1) b epsilon Y)
local notation "P" => TypeAProductCorrectedFixedR10.schemeWord L (Index r) (Fin n) p s
  (fun _=>k) (fun j=>arrowGraph r b epsilon (CycleFactorReversalR9.previous r j)) (fun _=>1) T

include hH0 hstep hwrap hD in
theorem residual (j : Index r) :
    C0⁻¹*T j*matrixAction L (iterateFrobeniusEquiv L p (D.step (s j))) (D.graph (s j)) C0=
      D.primalInner (s j)*permutationUnit L (D.permutation (s j)) := by
  change C0⁻¹*T j*matrixAction L (iterateFrobeniusEquiv L p (D.toMatrixData.step (s j)))
    (D.toMatrixData.graph (s j)) C0=
      D.toMatrixData.primalInner (s j)*permutationUnit L (D.toMatrixData.permutation (s j))
  rw [hD]
  simp only [TypeANormalizedPairedMatrixR10.matrixData,Equiv.apply_symm_apply]
  exact TypeAOriginalOrderedSchemeSquareR10.residual r n L p k b epsilon v E C0 Y
    (wrapInner (Fin n) L p k (r+1) b epsilon Y) H hH0 hstep hwrap j

include hD in
theorem target_eq :
    TypeAProductCorrectedFixedR10.schemeWord L (Index r) (Fin n) p s
      (fun j=>D.step (s j)) (fun j=>D.graph (s j)) (fun _=>1) T=P := by
  change TypeAProductCorrectedFixedR10.schemeWord L (Index r) (Fin n) p s
    (fun j=>D.toMatrixData.step (s j)) (fun j=>D.toMatrixData.graph (s j)) (fun _=>1) T=P
  rw [hD]
  rfl

def fixedEquiv : rationalGroup L p D false ≃* GroupSchemeFixedPointActionR8.fixedPoints L P :=
  (TypeANativeConjugateFixedR10.fixedEquiv L p D C0 T
    (residual L p r n hn k hk b epsilon v E w C0 Y H hH0 hstep hwrap D hD)).trans
    (MulEquiv.subgroupCongr (congrArg (GroupSchemeFixedPointActionR8.fixedPoints L)
      (target_eq L p r n hn k hk b epsilon v E w Y H D hD)))

theorem fixedEquiv_coordinate (x : rationalGroup L p D false) (j : Index r) :
    SpecialLinearGroup.toGL (specialPointEquiv L (Fin n)
      (pointProjection L (Index r) (fun _=>specialScheme L (Fin n)) j
        (fixedEquiv L p r n hn k hk b epsilon v E w C0 Y H hH0 hstep hwrap D hD x).val))=
      C0*x.val j*C0⁻¹ := by
  rw [fixedEquiv,MulEquiv.trans_apply]
  exact (congrArg
    (fun q => SpecialLinearGroup.toGL (specialPointEquiv L (Fin n)
      (pointProjection L (Index r) (fun _=>specialScheme L (Fin n)) j q)))
    (MulEquiv.subgroupCongr_apply
      (congrArg (GroupSchemeFixedPointActionR8.fixedPoints L)
        (target_eq L p r n hn k hk b epsilon v E w Y H D hD))
      (TypeANativeConjugateFixedR10.fixedEquiv L p D C0 T
        (residual L p r n hn k hk b epsilon v E w C0 Y H hH0 hstep hwrap D hD) x))).trans
    (TypeANativeConjugateFixedR10.fixedEquiv_coordinate L p D C0 T
      (residual L p r n hn k hk b epsilon v E w C0 Y H hH0 hstep hwrap D hD) x j)

end Feit.TypeAOrderedNativeSkewFixedR10
