import Feit.E7OrderFourOriginalUniformSourceR50

/-! The preferred raw DL pairing has its genuine Frobenius shift. Reindexing
the columns by the inverse shift gives the ordinary Weyl class-function
coordinates used by the SAME Jordan source. This is only group cancellation
and the literal scalar-product formula; the raw uniform expansion remains
shifted. Actual root/field/component actions must preserve that same shift.
No orthogonality, character classification, or factor action is inferred. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.E7OrderFourOriginalUniformCoordinatesR50

def normalizedDL {W U : Type*} [Group W]
    (raw : W → U → ℂ) (shift : W) (w : W) (x : U) : ℂ :=
  raw (w * shift⁻¹) x

def normalizedProjection {I W : Type*} [Group W]
    (raw : I → W → ℂ) (shift : W) (i : I) (w : W) : ℂ :=
  raw i (w * shift⁻¹)

theorem normalized_projection_formula {I W : Type*} [Group W]
    (raw : I → W → ℂ) (shift : W) (scale : I → ℂ) (rho : I → W → ℂ)
    (hraw : ∀ i w, raw i w = scale i * rho i (w * shift))
    (i : I) (w : W) :
    normalizedProjection raw shift i w = scale i * rho i w := by
  unfold normalizedProjection
  rw [hraw]
  simp only [mul_assoc, inv_mul_cancel, mul_one]

theorem normalized_projection_class {I W : Type*} [Group W]
    (raw : I → W → ℂ) (shift : W) (scale : I → ℂ) (rho : I → Irr W)
    (hraw : ∀ i w, raw i w = scale i * rho i (w * shift))
    (i : I) (w v : W) :
    normalizedProjection raw shift i (v * w * v⁻¹) =
      normalizedProjection raw shift i w := by
  rw [normalized_projection_formula raw shift scale (fun i => rho i) hraw,
    normalized_projection_formula raw shift scale (fun i => rho i) hraw,
    Irr.apply_conj]

theorem normalization_reindex {W : Type*} [Group W]
    (action : MulAut W) (shift : W) (hshift : action shift = shift) (w : W) :
    action (w * shift⁻¹) = action w * shift⁻¹ := by
  simp only [map_mul, map_inv, hshift]

theorem normalized_projection_covariance {I W : Type*} [Group W]
    (raw : I → W → ℂ) (shift : W) (label : I → I)
    (action : MulAut W) (hshift : action shift = shift)
    (hcovariance : ∀ i w, raw (label i) w = raw i (action w))
    (i : I) (w : W) :
    normalizedProjection raw shift (label i) w =
      normalizedProjection raw shift i (action w) := by
  unfold normalizedProjection
  rw [hcovariance, normalization_reindex action shift hshift]

theorem normalized_DL_covariance {W U : Type*} [Group W]
    (raw : W → U → ℂ) (shift : W) (pointAction : U → U)
    (action : MulAut W) (hshift : action shift = shift)
    (hcovariance : ∀ w x, raw w (pointAction x) = raw (action w) x)
    (w : W) (x : U) :
    normalizedDL raw shift w (pointAction x) =
      normalizedDL raw shift (action w) x := by
  unfold normalizedDL
  rw [hcovariance, normalization_reindex action shift hshift]

/-- Attach the published raw scalar-product row to the SAME Jordan map.
The inverse-shift column equality is a literal choice of coordinates. -/
theorem original_projection_from_raw_pairing
    {C D H U W I : Type*} [CommGroup C] [Group D]
    [Group H] [Finite H] [Group U] [Finite U] [Group W]
    {iota : C →* D} {sigma : MulAut C} {F : MulAut D} {s : D}
    {M : Subgroup H} [M.Normal]
    (J : E7D4OriginalSelectedJordanR45.JordanSource
      (U := U) (W := W) (I := I) iota sigma F s M)
    (raw : W → U → ℂ) (shift : W) (scale : I → ℂ) (rho : I → W → ℂ)
    (hcolumns : ∀ w x, J.deligneLusztig w x = normalizedDL raw shift w x)
    (hpairing : ∀ i w,
      letI : Fintype U := Fintype.ofFinite U
      (Nat.card U : ℂ)⁻¹ * ∑ x : U, J.unipotent i x * star (raw w x) =
        scale i * rho i (w * shift))
    (i : I) (w : W) : J.projection i w = scale i * rho i w := by
  letI : Fintype U := Fintype.ofFinite U
  rw [J.projection_eq]
  simp_rw [hcolumns]
  change (Nat.card U : ℂ)⁻¹ *
      ∑ x : U, J.unipotent i x * star (raw (w * shift⁻¹) x) = _
  rw [hpairing]
  simp only [mul_assoc, inv_mul_cancel, mul_one]

set_option pp.maxSteps 20000 in
#check normalized_projection_formula
set_option pp.maxSteps 20000 in
#check normalized_projection_class
set_option pp.maxSteps 20000 in
#check normalization_reindex
set_option pp.maxSteps 20000 in
#check normalized_projection_covariance
set_option pp.maxSteps 20000 in
#check normalized_DL_covariance
set_option pp.maxSteps 20000 in
#check original_projection_from_raw_pairing
end Feit.E7OrderFourOriginalUniformCoordinatesR50
