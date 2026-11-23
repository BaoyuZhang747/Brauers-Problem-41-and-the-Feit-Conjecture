import Feit.E7OrderFourOriginalLabelsR46
import Feit.E7D4OriginalSelectedJordanR45
import Feit.E7IsolatedJordanTransportR36

/-! The same A3 x A3 x A1 Jordan source used by the original order-four
conclusion. Raw shifted uniform expansion, injective unipotent restriction,
and the literal selected-inversion / positive-field torus reindexings
derive the label and projection formulas. The nonidentity component swap
is separate. No projection-fixity or label-fixity outcome is a source field.
Original finite E7 and uniform-source applicability remain explicit. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace Feit.E7OrderFourOriginalUniformSourceR50
open E7OrderFourOriginalLabelsR46 E7D4OriginalSelectedJordanR45

variable {C D H U W : Type} [CommGroup C] [Group D]
  [Group H] [Finite H] [Group U] [Finite U] [Group W]
  {iota : C →* D} {sigma : MulAut C} {F : MulAut D} {s : D}
  {M : Subgroup H} [M.Normal]

/-- Uniform data on the full centralizer's same unipotent family. The
cover only needs injective unipotent restriction, not finite surjectivity. -/
structure Source
    (J : JordanSource (U := U) (W := W) (I := SplitLabel) iota sigma F s M)
    (inverter : D) (fieldLabel : Equiv.Perm SplitLabel) where
  coverType : Type
  cover : coverType → U
  [weylFintype : Fintype W]
  restriction_injective : Function.Injective
    (fun i : SplitLabel => fun x => J.unipotent i (cover x))
  weylCharacter : SplitLabel → Irr W
  torusFunction : W → coverType → ℂ
  scale : SplitLabel → ℂ
  shift : W
  uniform_formula : ∀ i x, J.unipotent i (cover x) =
    scale i * ∑ w : W, weylCharacter i (w * shift) * torusFunction w x
  opposition : ℕ → coverType → coverType
  oppositionWeyl : ℕ → W
  opposition_shift : ∀ m, Commute (oppositionWeyl m) shift
  opposition_covariance : ∀ m i x,
    J.unipotent
      (J.conjugationLabel (s ^ (2 * m + 1)) (selectedInverter inverter m) i)
      (cover x) = J.unipotent i (cover (opposition m x))
  opposition_torus : ∀ m w x, torusFunction w (opposition m x) =
    torusFunction (oppositionWeyl m * w * (oppositionWeyl m)⁻¹) x
  field : coverType → coverType
  fieldWeyl : W
  field_shift : Commute fieldWeyl shift
  field_covariance : ∀ i x,
    J.unipotent (fieldLabel i) (cover x) = J.unipotent i (cover (field x))
  field_torus : ∀ w x, torusFunction w (field x) =
    torusFunction (fieldWeyl * w * fieldWeyl⁻¹) x

variable
  (J : JordanSource (U := U) (W := W) (I := SplitLabel) iota sigma F s M)
  (inverter : D) (fieldLabel : Equiv.Perm SplitLabel)
  (R : Source J inverter fieldLabel)

include R in
theorem original_selected_label (m : ℕ) (i : SplitLabel) :
    J.conjugationLabel (s ^ (2 * m + 1)) (selectedInverter inverter m) i = i := by
  letI : Fintype W := R.weylFintype
  exact E7IsolatedJordanTransportR36.uniform_label_fixed
    J.unipotent R.cover R.restriction_injective R.weylCharacter
    R.torusFunction R.scale R.shift R.uniform_formula
    (J.conjugationLabel (s ^ (2 * m + 1)) (selectedInverter inverter m))
    (R.opposition m) (R.oppositionWeyl m) (R.opposition_shift m)
    (R.opposition_covariance m) (R.opposition_torus m) i

include R in
theorem original_field_label (i : SplitLabel) : fieldLabel i = i := by
  letI : Fintype W := R.weylFintype
  exact E7IsolatedJordanTransportR36.uniform_label_fixed
    J.unipotent R.cover R.restriction_injective R.weylCharacter
    R.torusFunction R.scale R.shift R.uniform_formula
    fieldLabel R.field R.fieldWeyl R.field_shift R.field_covariance R.field_torus i

theorem original_selected_projection (m : ℕ) (i : SplitLabel) (w : W) :
    J.projection
      (J.conjugationLabel (s ^ (2 * m + 1)) (selectedInverter inverter m) i) w =
      J.projection i (R.oppositionWeyl m * w * (R.oppositionWeyl m)⁻¹) := by
  rw [original_selected_label J inverter fieldLabel R m i]
  exact (J.projection_class i w (R.oppositionWeyl m)).symm

theorem original_field_projection (i : SplitLabel) (w : W) :
    J.projection (fieldLabel i) w =
      J.projection i (R.fieldWeyl * w * R.fieldWeyl⁻¹) := by
  rw [original_field_label J inverter fieldLabel R i]
  exact (J.projection_class i w R.fieldWeyl).symm

set_option pp.maxSteps 20000 in
#check Source
set_option pp.maxSteps 20000 in
#check Source.mk
set_option pp.maxSteps 20000 in
#check original_selected_label
set_option pp.maxSteps 20000 in
#check original_field_label
set_option pp.maxSteps 20000 in
#check original_selected_projection
set_option pp.maxSteps 20000 in
#check original_field_projection
end Feit.E7OrderFourOriginalUniformSourceR50
