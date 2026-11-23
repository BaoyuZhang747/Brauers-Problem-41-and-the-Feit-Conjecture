import Feit.ClosedGroupSchemeKernelIsoR10
import Feit.SpecialLinearSelectedOrderedRadicalsR10

/-! WORK ONLY. The concrete parabolic is the actual weighted triangular
scheme in the SAME selected frame. Its strict and Levi inclusions are the
existing matrix inclusions. Each original radical is identified with its
own SAME-frame strict model by a constructed closed-group-scheme iso.
No constant-varying Lang isomorphism or inverse Frobenius is constructed.
Classical parabolic/dual-radical recognition and751/875 remain separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearSelectedRadicalPresentationR10
open SpecialLinearStrictAlgebraicR8 SpecialLinearInnerGraphSchemeR8
open MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
variable (L I : Type) [Field L] [Fintype I] [DecidableEq I]

/-- Literal weighted triangular model, with its original frame inclusion. -/
def parabolicInclusion (u : I → ℤ) (C : GeneralLinearGroup I L) :
    SpecialLinearTriangularSchemeR6.specialGroup L I u ⟶ ambientGroup L I :=
  SpecialLinearTriangularAmbientR6.ambientInclusion L I u ≫ (innerHom L I C).hom

theorem strict_factor (u : I → ℤ) (C : GeneralLinearGroup I L) :
    SpecialLinearStrictSchemeR6.inclusion L I u ≫ parabolicInclusion L I u C=
      SpecialLinearStrictAlgebraicR8.inclusion L I u ≫ (innerHom L I C).hom :=
  (Category.assoc _ _ _).symm

theorem levi_factor (u : I → ℤ) (C : GeneralLinearGroup I L) :
    SpecialLinearTriangularProjectionSchemeR6.inclusion L I u ≫
      parabolicInclusion L I u C=
    SpecialLinearAmbientSchemeR6.ambientInclusion L I u ≫ (innerHom L I C).hom := by
  rw [parabolicInclusion,←Category.assoc,SpecialLinearTriangularAmbientR6.section_ambient]

private theorem framed_closed (u : I → ℤ) (C : GeneralLinearGroup I L) :
    IsClosedImmersion
      (SpecialLinearStrictAlgebraicR8.inclusion L I u ≫ (innerHom L I C).hom).hom.hom.left := by
  letI := SpecialLinearStrictAlgebraicR8.inclusion_isClosedImmersion L I u
  change IsClosedImmersion ((SpecialLinearStrictAlgebraicR8.inclusion L I u).hom.hom.left ≫
    (innerHom L I C).hom.hom.hom.left)
  infer_instance

variable [IsAlgClosed L] (p : ℕ) [Fact p.Prime] [CharP L p]
  (w : I → ℤ) (k : ℕ) (b : Bool) (v : Equiv.Perm I)
  (hv : ∀i j,w (v i)=w (v j) ↔ w i=w j)
  (H : ℕ → GeneralLinearWeightCentralizerR6.centralizer I w L)
  (Y C0 : GeneralLinearGroup I L) (hH0 : H 0=1)
  (hstep : ∀j,Y*matrixAction L (iterateFrobeniusEquiv L p k) b (C0*(H j).val)=
    C0*(H (j+1)).val*permutationUnit L v)

def constantIso (j : ℕ) : strictGroup L I w ≅ strictGroup L I w :=
  ClosedGroupSchemeKernelIsoR10.iso L
    (SpecialLinearStrictAlgebraicR8.inclusion L I w ≫ (innerHom L I C0).hom)
    (SpecialLinearStrictAlgebraicR8.inclusion L I w ≫ (innerHom L I (C0*(H j).val)).hom)
    (framed_closed L I w C0) (framed_closed L I w (C0*(H j).val))
    (SpecialLinearSelectedOrderedRadicalsR10.constant_kernel L I w H C0 j)

theorem constantIso_square (j : ℕ) :
    (constantIso L I w H C0 j).hom ≫
      (SpecialLinearStrictAlgebraicR8.inclusion L I w ≫
        (innerHom L I (C0*(H j).val)).hom)=
    SpecialLinearStrictAlgebraicR8.inclusion L I w ≫ (innerHom L I C0).hom :=
  ClosedGroupSchemeKernelIsoR10.iso_hom_fac _ _ _ _ _ _

include hv hH0 hstep in
def varyingIso (n j : ℕ) : SpecialLinearSkewStrictFamilyR8.group L I w b 1 n ≅
    strictGroup L I (SpecialLinearSkewStrictFamilyR8.weight I w b v n) :=
  ClosedGroupSchemeKernelIsoR10.iso L
    (SpecialLinearSkewStrictFamilyR8.inclusion L I p w k b 1 Y C0 n)
    (SpecialLinearStrictAlgebraicR8.inclusion L I
      (SpecialLinearSkewStrictFamilyR8.weight I w b v n) ≫
        (innerHom L I (C0*(H j).val)).hom)
    (SpecialLinearSkewStrictFamilyR8.inclusion_closed L I p w k b 1 Y C0 n)
    (framed_closed L I (SpecialLinearSkewStrictFamilyR8.weight I w b v n) (C0*(H j).val))
    (SpecialLinearSelectedOrderedRadicalsR10.varying_kernel
      L I p w k b v hv H Y C0 hH0 hstep n j)

theorem varyingIso_square (n j : ℕ) :
    (varyingIso L I p w k b v hv H Y C0 hH0 hstep n j).hom ≫
      (SpecialLinearStrictAlgebraicR8.inclusion L I
        (SpecialLinearSkewStrictFamilyR8.weight I w b v n) ≫
          (innerHom L I (C0*(H j).val)).hom)=
    SpecialLinearSkewStrictFamilyR8.inclusion L I p w k b 1 Y C0 n :=
  ClosedGroupSchemeKernelIsoR10.iso_hom_fac _ _ _ _ _ _

end Feit.SpecialLinearSelectedRadicalPresentationR10
