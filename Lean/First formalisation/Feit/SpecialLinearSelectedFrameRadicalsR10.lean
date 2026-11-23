import Feit.SpecialLinearFixedFrameStrictFamilyR10

/-! WORK ONLY. The existing selected frame equations identify the actual
original iterated strict family with ordered radicals in the SAME C0 frame.
R is exactly H 1; no new frame or permutation is chosen. The final equality
retains the existing original-family image theorem's review boundary (751).
It supplies no parabolic, duality, rational-series or BDR input. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearSelectedFrameRadicalsR10
open SpecialLinearStrictAlgebraicR8 SpecialLinearInnerGraphSchemeR8
open MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p] (w : I → ℤ) (k : ℕ) (b : Bool)
  (v : Equiv.Perm I) (hv : ∀i j, w (v i)=w (v j) ↔ w i=w j)
  (H : ℕ → GeneralLinearWeightCentralizerR6.centralizer I w L)
  (Y C0 : GeneralLinearGroup I L) (hH0 : H 0=1)
  (hstep : ∀j, Y*matrixAction L (iterateFrobeniusEquiv L p k) b (C0*(H j).val)=
    C0*(H (j+1)).val*permutationUnit L v)

include hv hH0 hstep in
theorem original_iterate_kernel (n : ℕ) :
    ((SpecialLinearStrictAlgebraicR8.inclusion L I w ≫ (innerHom L I C0).hom) ≫
      (End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b 1 Y))^n).hom.hom.left.ker =
        (SpecialLinearFixedFrameStrictFamilyR10.inclusion L I w b v C0 n).hom.hom.left.ker := by
  have hz : (H 0).val=1 := congrArg Subtype.val hH0
  have hp : permutationUnit L (1 : Equiv.Perm I)=1 :=
    map_one (Matrix.permMatrixHom (R:=L) (n:=I)).toHomUnits
  have hC : Y*permutationUnit L (1 : Equiv.Perm I)*
      matrixAction L (iterateFrobeniusEquiv L p k) b C0=
        C0*(H 1).val*permutationUnit L v := by
    simpa only [hp,mul_one,hz,zero_add] using hstep 0
  exact SpecialLinearFixedFrameStrictFamilyR10.original_iterate_kernel
    L I p w k b v hv (H 1) Y C0 hC n

include hv hH0 hstep in
theorem actual_family_kernel (n : ℕ) :
    (SpecialLinearSkewStrictFamilyR8.inclusion L I p w k b 1 Y C0 n).hom.hom.left.ker =
      (SpecialLinearFixedFrameStrictFamilyR10.inclusion L I w b v C0 n).hom.hom.left.ker := by
  have hactual := SpecialLinearSkewStrictFamilyR8.image_kernel L I p w k b 1 Y C0 n
  have hfixed := original_iterate_kernel L I p w k b v hv H Y C0 hH0 hstep n
  exact hactual.symm.trans hfixed

end Feit.SpecialLinearSelectedFrameRadicalsR10
