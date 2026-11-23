import Feit.ScalarLabelAllPairRestrictionR7
import Feit.ScalarLabelConjugateRestrictionR7

/-! SAME-coordinate restriction of an actual scalar-stabilizing semilinear
matrix action. The conjugator is arbitrary and retained literally; the
original source matrix equation derives preservation of its SAME graph-chosen
all-pair subgroup; the full-orbit subgroup is not substituted. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelAllPairConjugateRestrictionR7
open Matrix StandardUnitaryMatrixActionsR7 MatrixPermutationConjugationR3
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelProjectiveCentralizerR6 ScalarLabelConjugateRestrictionR7

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n) (v : Lˣ)
  (hgraph : ∀x,ScalarLabelWeightedSupportR6.weight L phi d n lam (v*x⁻¹)=
    ScalarLabelWeightedSupportR6.weight L phi d n lam x)
local notation "S" => Index L phi d n lam
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L phi d n lam v hgraph
variable (J : Type*) [Fintype J] [DecidableEq J]

def image (a : S ≃ J) (h : GeneralLinearGroup J L) : Subgroup (GeneralLinearGroup J L) :=
  (SpecialLinearWeightBlocksR6.specialCentralizer S W L).map
    ((coordinate L phi d n lam J a h).toMonoidHom.comp SpecialLinearGroup.toGL)

theorem mem_image_iff (a : S ≃ J) (h : GeneralLinearGroup J L) (x : GeneralLinearGroup J L) :
    x∈image L phi d n lam v hgraph J a h ↔
      (coordinate L phi d n lam J a h).symm x∈SpecialCentralizerImageLangR7.image S W L := by
  constructor
  · rintro ⟨s,hs,hx⟩
    refine ⟨s,hs,?_⟩
    change SpecialLinearGroup.toGL s=(coordinate L phi d n lam J a h).symm x
    change coordinate L phi d n lam J a h (SpecialLinearGroup.toGL s)=x at hx
    rw [←hx,MulEquiv.symm_apply_apply]
  · rintro ⟨s,hs,hx⟩
    refine ⟨s,hs,?_⟩
    change coordinate L phi d n lam J a h (SpecialLinearGroup.toGL s)=x
    change SpecialLinearGroup.toGL s=(coordinate L phi d n lam J a h).symm x at hx
    rw [hx,MulEquiv.apply_symm_apply]

theorem preserves_image (a : S ≃ J) (h : GeneralLinearGroup J L) (sigma : L≃+*L) (b : Bool) (k : GeneralLinearGroup J L) (z : Lˣ)
    (hs : (MulAut.conj k*matrixAction L (I:=J) sigma b)
      (coordinate L phi d n lam J a h (matrix L phi d n lam))=
        GeneralLinearGroup.scalar J z*coordinate L phi d n lam J a h (matrix L phi d n lam))
    (x : GeneralLinearGroup J L) :
    (MulAut.conj k*matrixAction L (I:=J) sigma b) x∈image L phi d n lam v hgraph J a h ↔
      x∈image L phi d n lam v hgraph J a h := by
  have hs' : correction L phi d n lam J a h sigma b k*
      matrixAction L (I:=S) sigma b (matrix L phi d n lam)*(correction L phi d n lam J a h sigma b k)⁻¹=
        GeneralLinearGroup.scalar S z*matrix L phi d n lam := by
    apply (coordinate L phi d n lam J a h).injective
    change coordinate L phi d n lam J a h
      ((MulAut.conj (correction L phi d n lam J a h sigma b k)*matrixAction L (I:=S) sigma b) (matrix L phi d n lam))=_
    rw [coordinate_action,hs,map_mul,coordinate_scalar]
  have hx := coordinate_action L phi d n lam J a h sigma b k
    ((coordinate L phi d n lam J a h).symm x)
  rw [MulEquiv.apply_symm_apply] at hx
  rw [mem_image_iff,mem_image_iff,←hx,MulEquiv.symm_apply_apply]
  exact ScalarLabelAllPairRestrictionR7.special_image_preserved L phi d n lam v hgraph sigma b
    (correction L phi d n lam J a h sigma b k) z hs' _

def restriction (a : S ≃ J) (h : GeneralLinearGroup J L) (sigma : L≃+*L) (b : Bool) (k : GeneralLinearGroup J L) (z : Lˣ)
    (hs : (MulAut.conj k*matrixAction L (I:=J) sigma b)
      (coordinate L phi d n lam J a h (matrix L phi d n lam))=
        GeneralLinearGroup.scalar J z*coordinate L phi d n lam J a h (matrix L phi d n lam)) :
    MulAut (image L phi d n lam v hgraph J a h) where
  toFun x := ⟨(MulAut.conj k*matrixAction L (I:=J) sigma b) x.val,
    (preserves_image L phi d n lam v hgraph J a h sigma b k z hs x.val).mpr x.property⟩
  invFun x := ⟨(MulAut.conj k*matrixAction L (I:=J) sigma b).symm x.val,by
    apply (preserves_image L phi d n lam v hgraph J a h sigma b k z hs _).mp
    simpa only [MulEquiv.apply_symm_apply] using x.property⟩
  left_inv x := Subtype.ext ((MulAut.conj k*matrixAction L (I:=J) sigma b).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((MulAut.conj k*matrixAction L (I:=J) sigma b).apply_symm_apply x.val)
  map_mul' x y := Subtype.ext (map_mul (MulAut.conj k*matrixAction L (I:=J) sigma b) x.val y.val)

theorem restriction_val (a : S ≃ J) (h : GeneralLinearGroup J L) (sigma : L≃+*L) (b : Bool) (k : GeneralLinearGroup J L) (z : Lˣ)
    (hs : (MulAut.conj k*matrixAction L (I:=J) sigma b)
      (coordinate L phi d n lam J a h (matrix L phi d n lam))=
        GeneralLinearGroup.scalar J z*coordinate L phi d n lam J a h (matrix L phi d n lam))
    (x : image L phi d n lam v hgraph J a h) :
    (restriction L phi d n lam v hgraph J a h sigma b k z hs x).val=
      (MulAut.conj k*matrixAction L (I:=J) sigma b) x.val := rfl

end Feit.ScalarLabelAllPairConjugateRestrictionR7
