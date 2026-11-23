import Feit.SpecialLinearStrictGeneralLinearSchemeR8
import Feit.SpecialLinearStrictSchemeNormalizerR8

/-! WORK ONLY. A SAME equality-weight Levi element acts on every ordered
strict radical with the same weight fibres. We construct its membership in
each actual centralizer and use the represented strict-group automorphism.
Consequently C0 and C0*H give equal schematic image kernels for that radical.
No frame is selected here; a source application uses its existing H_j.
This is an all-algebra scheme statement, with no inverse Frobenius and no
reduced subgroup or BDR comparison claim. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearOrderedRadicalFramesR10
open GeneralLinearWeightCentralizerR6 SpecialLinearStrictAlgebraicR8
open SpecialLinearInnerGraphSchemeR8
variable (L I : Type) [Field L] [Fintype I] [DecidableEq I]
  (w u : I → ℤ) (hu : ∀i j,u i=u j ↔ w i=w j)

/-- The SAME matrix is checked against the actual changed-weight centralizer. -/
def reweight (H : centralizer I w L) : centralizer I u L :=
  ⟨H.val,by
    apply (mem_centralizer I u L H.val).mpr
    intro i j hij
    exact (mem_centralizer I w L H.val).mp H.property i j
      (fun h=>hij ((hu i j).mpr h))⟩

/-- Ordered-radical normalization, witnessed by the actual strict-scheme automorphism. -/
theorem inclusion_square (H : centralizer I w L) :
    SpecialLinearStrictAlgebraicR8.inclusion L I u ≫ (innerHom L I H.val).hom=
      (SpecialLinearStrictGeneralLinearSchemeR8.automorphism L I u
        (reweight L I w u hu H)).hom ≫ SpecialLinearStrictAlgebraicR8.inclusion L I u := by
  have hv : (reweight L I w u hu H).val=H.val := rfl
  simpa only [hv] using SpecialLinearStrictGeneralLinearSchemeR8.inclusion_square
    L I u (reweight L I w u hu H)

theorem frame_square (C0 : GeneralLinearGroup I L) (H : centralizer I w L) :
    SpecialLinearStrictAlgebraicR8.inclusion L I u ≫ (innerHom L I (C0*H.val)).hom=
      (SpecialLinearStrictGeneralLinearSchemeR8.automorphism L I u
        (reweight L I w u hu H)).hom ≫
          (SpecialLinearStrictAlgebraicR8.inclusion L I u ≫ (innerHom L I C0).hom) := by
  have hm : (innerHom L I (C0*H.val)).hom=
      (innerHom L I H.val).hom ≫ (innerHom L I C0).hom := by
    rw [map_mul]
    rfl
  rw [hm,←Category.assoc,inclusion_square L I w u hu H,Category.assoc]

include hu in
theorem frame_kernel (C0 : GeneralLinearGroup I L) (H : centralizer I w L) :
    (SpecialLinearStrictAlgebraicR8.inclusion L I u ≫
      (innerHom L I (C0*H.val)).hom).hom.hom.left.ker=
    (SpecialLinearStrictAlgebraicR8.inclusion L I u ≫
      (innerHom L I C0).hom).hom.hom.left.ker := by
  have hs := congrArg (fun f : strictGroup L I u ⟶ ambientGroup L I=>f.hom.hom.left)
    (frame_square L I w u hu C0 H)
  rw [hs]
  exact Scheme.Hom.ker_comp_of_isIso _ _

end Feit.SpecialLinearOrderedRadicalFramesR10
