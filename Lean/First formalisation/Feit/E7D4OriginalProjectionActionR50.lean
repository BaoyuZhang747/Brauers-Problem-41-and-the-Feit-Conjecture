import Feit.E7D4OriginalSelectedJordanR45

/-! Scalar-product covariance on the SAME full unipotent family.
Only finite-sum reindexing is used; the unipotents need not be uniform.
The original rational transporter/field maps act on actual finite points
and normalized DL columns. Their identification with the original root
action is separate. No projection or selected-label outcome is input. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.E7D4OriginalProjectionActionR50
open E7D4OriginalSelectedJordanR45

variable {C D H U W I : Type} [CommGroup C] [Group D]
  [Group H] [Finite H] [Group U] [Finite U] [Group W]
  {iota : C →* D} {sigma : MulAut C} {F : MulAut D} {s : D}
  {M : Subgroup H} [M.Normal]
  (J : JordanSource (U := U) (W := W) (I := I) iota sigma F s M)

theorem original_projection_reindex (label : I → I) (reindex : W → W)
    (points : U ≃ U)
    (hUnipotent : ∀ i x, J.unipotent (label i) (points x) = J.unipotent i x)
    (hColumns : ∀ w x, J.deligneLusztig w (points x) = J.deligneLusztig (reindex w) x)
    (i : I) (w : W) :
    J.projection (label i) w = J.projection i (reindex w) := by
  letI : Fintype U := Fintype.ofFinite U
  rw [J.projection_eq, J.projection_eq]
  congr 1
  calc
    (∑ x : U, J.unipotent (label i) x * star (J.deligneLusztig w x)) =
        ∑ x : U, J.unipotent (label i) (points x) *
          star (J.deligneLusztig w (points x)) :=
      (Equiv.sum_comp points (fun x => J.unipotent (label i) x *
        star (J.deligneLusztig w x))).symm
    _ = ∑ x : U, J.unipotent i x * star (J.deligneLusztig (reindex w) x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hUnipotent, hColumns]

/-- The selected power transporter and actual positive field action have
their own point and normalized-column covariance, on one fixed J. -/
structure Source (inverter : D) (fieldLabel : Equiv.Perm I) where
  selectedPoints : ℕ → U ≃ U
  selectedWeyl : ℕ → W
  selected_unipotent : ∀ m i x,
    J.unipotent (J.conjugationLabel (s ^ (2 * m + 1))
      (selectedInverter inverter m) i) (selectedPoints m x) = J.unipotent i x
  selected_columns : ∀ m w x,
    J.deligneLusztig w (selectedPoints m x) =
      J.deligneLusztig (selectedWeyl m * w * (selectedWeyl m)⁻¹) x
  fieldPoints : U ≃ U
  fieldWeyl : W
  field_unipotent : ∀ i x,
    J.unipotent (fieldLabel i) (fieldPoints x) = J.unipotent i x
  field_columns : ∀ w x,
    J.deligneLusztig w (fieldPoints x) =
      J.deligneLusztig (fieldWeyl * w * fieldWeyl⁻¹) x

variable (inverter : D) (fieldLabel : Equiv.Perm I) (R : Source J inverter fieldLabel)

theorem original_selected_projection (m : ℕ) (i : I) (w : W) :
    J.projection (J.conjugationLabel (s ^ (2 * m + 1))
      (selectedInverter inverter m) i) w =
      J.projection i (R.selectedWeyl m * w * (R.selectedWeyl m)⁻¹) :=
  original_projection_reindex J _ _ (R.selectedPoints m)
    (R.selected_unipotent m) (R.selected_columns m) i w

theorem original_field_projection (i : I) (w : W) :
    J.projection (fieldLabel i) w =
      J.projection i (R.fieldWeyl * w * R.fieldWeyl⁻¹) :=
  original_projection_reindex J _ _ R.fieldPoints R.field_unipotent R.field_columns i w

/-- Both sides identify the same actual component pullback. The published
graph-two label action is applied to that same representative; it is not
an inner Weyl action or a consequence of counting the labels. -/
theorem original_component_projection (nw : D) (tau : I → I)
    (points : U ≃ U)
    (hActual : ∀ i x,
      J.unipotent (J.conjugationLabel s nw i) (points x) = J.unipotent i x)
    (hLabels : ∀ i x, J.unipotent (tau i) (points x) = J.unipotent i x)
    (i : I) (w : W) :
    J.projection (J.conjugationLabel s nw i) w = J.projection (tau i) w := by
  have hlabel : J.conjugationLabel s nw i = tau i := by
    apply J.unipotent_injective
    apply Irr.ext
    intro x
    obtain ⟨y, rfl⟩ := points.surjective x
    exact (hActual i y).trans (hLabels i y).symm
  rw [hlabel]

set_option pp.maxSteps 20000 in
#check Source
set_option pp.maxSteps 20000 in
#check Source.mk
set_option pp.maxSteps 20000 in
#check original_projection_reindex
set_option pp.maxSteps 20000 in
#check original_selected_projection
set_option pp.maxSteps 20000 in
#check original_field_projection
set_option pp.maxSteps 20000 in
#check original_component_projection
end Feit.E7D4OriginalProjectionActionR50
