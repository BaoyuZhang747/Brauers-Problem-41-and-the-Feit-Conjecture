import Feit.SpecialLinearSelectedFrameRadicalsR10
import Feit.SpecialLinearOrderedRadicalFramesR10

/-! WORK ONLY. Both original radicals, constant U0 and varying Ui, retain
exactly the SAME selected frame C0*Hj. The actual centralizer membership and
strict-scheme automorphism prove the frame changes. No new frame/permutation
is chosen; no root generation, reduced subgroup, source875 or BDR input is
inferred. The actual-family endpoint retains the source751 review boundary. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearSelectedOrderedRadicalsR10
open SpecialLinearStrictAlgebraicR8 SpecialLinearInnerGraphSchemeR8
open MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p] (w : I → ℤ) (k : ℕ) (b : Bool)
  (v : Equiv.Perm I) (hv : ∀i j,w (v i)=w (v j) ↔ w i=w j)
  (H : ℕ → GeneralLinearWeightCentralizerR6.centralizer I w L)
  (Y C0 : GeneralLinearGroup I L) (hH0 : H 0=1)
  (hstep : ∀j,Y*matrixAction L (iterateFrobeniusEquiv L p k) b (C0*(H j).val)=
    C0*(H (j+1)).val*permutationUnit L v)

/-- The actual constant radical in any of these SAME selected frames. -/
theorem constant_kernel (j : ℕ) :
    (SpecialLinearStrictAlgebraicR8.inclusion L I w ≫ (innerHom L I C0).hom).hom.hom.left.ker=
    (SpecialLinearStrictAlgebraicR8.inclusion L I w ≫
      (innerHom L I (C0*(H j).val)).hom).hom.hom.left.ker :=
  (SpecialLinearOrderedRadicalFramesR10.frame_kernel L I w w
    (fun _ _=>Iff.rfl) C0 (H j)).symm

include hv hH0 hstep in
/-- The actual varying radical in the identical selected frame. -/
theorem varying_kernel (n j : ℕ) :
    (SpecialLinearSkewStrictFamilyR8.inclusion L I p w k b 1 Y C0 n).hom.hom.left.ker=
    (SpecialLinearStrictAlgebraicR8.inclusion L I
      (SpecialLinearSkewStrictFamilyR8.weight I w b v n) ≫
      (innerHom L I (C0*(H j).val)).hom).hom.hom.left.ker := by
  have hactual := SpecialLinearSelectedFrameRadicalsR10.actual_family_kernel
    L I p w k b v hv H Y C0 hH0 hstep n
  have hframe := SpecialLinearOrderedRadicalFramesR10.frame_kernel L I w
    (SpecialLinearSkewStrictFamilyR8.weight I w b v n)
    (SpecialLinearFixedFrameStrictFamilyR10.weight_fibers I w b v hv n) C0 (H j)
  exact hactual.trans hframe.symm

end Feit.SpecialLinearSelectedOrderedRadicalsR10
