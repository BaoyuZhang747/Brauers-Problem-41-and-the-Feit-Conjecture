import Feit.E7D4OriginalProjectionActionR50

/-! The twisted D4 projection is indexed by its actual Frobenius coset,
not by an unshifted Weyl group. Extend its normalized DL columns by zero
to the actual extended Weyl group. Scalar products, label injectivity,
class invariance and point covariance then give the precise group-indexed
interface used by the retained JordanSource. The original extended group,
coset and published column/class formulas remain explicit source data. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.E7D4OriginalFrobeniusCosetR51

variable {W U I : Type*} [Group W] [Group U] [Finite U]

def zeroExtend (S : Set W) (f : S → ℂ) (w : W) : ℂ := by
  classical
  exact if h : w ∈ S then f ⟨w, h⟩ else 0

theorem original_coset_restriction (S : Set W) (f : S → ℂ) (w : S) :
    zeroExtend S f w = f w := by
  simp only [zeroExtend, dif_pos w.property]

theorem original_projection_injective (S : Set W) (projection : I → S → ℂ)
    (hinjective : Function.Injective projection) :
    Function.Injective (fun i => zeroExtend S (projection i)) := by
  intro i j h
  apply hinjective
  funext w
  have hw := congrFun h (w : W)
  simpa only [original_coset_restriction] using hw

theorem original_projection_eq (S : Set W) (unipotent : I → U → ℂ)
    (columns : S → U → ℂ) (projection : I → S → ℂ)
    (hprojection : ∀ i w, projection i w =
      letI : Fintype U := Fintype.ofFinite U
      (Nat.card U : ℂ)⁻¹ * ∑ u : U, unipotent i u * star (columns w u))
    (i : I) (w : W) :
    zeroExtend S (projection i) w =
      letI : Fintype U := Fintype.ofFinite U
      (Nat.card U : ℂ)⁻¹ * ∑ u : U, unipotent i u *
        star (zeroExtend S (fun t => columns t u) w) := by
  classical
  letI : Fintype U := Fintype.ofFinite U
  by_cases hw : w ∈ S
  · simpa only [zeroExtend, dif_pos hw] using hprojection i ⟨w, hw⟩
  · simp [zeroExtend, hw]

theorem original_projection_class (S : Set W)
    (hstable : ∀ v w : W, v * w * v⁻¹ ∈ S ↔ w ∈ S)
    (projection : I → S → ℂ)
    (hclass : ∀ i (w : S) v (h : v * w.val * v⁻¹ ∈ S),
      projection i ⟨v * w.val * v⁻¹, h⟩ = projection i w)
    (i : I) (w v : W) :
    zeroExtend S (projection i) (v * w * v⁻¹) = zeroExtend S (projection i) w := by
  classical
  by_cases hw : w ∈ S
  · have hc := (hstable v w).mpr hw
    simpa only [zeroExtend, dif_pos hc, dif_pos hw] using hclass i ⟨w, hw⟩ v hc
  · have hc : v * w * v⁻¹ ∉ S := fun h => hw ((hstable v w).mp h)
    simp only [zeroExtend, dif_neg hc, dif_neg hw]

theorem original_columns_covariance (S : Set W)
    (hstable : ∀ v w : W, v * w * v⁻¹ ∈ S ↔ w ∈ S)
    (columns : S → U → ℂ) (points : U ≃ U) (v : W)
    (hcolumns : ∀ (w : S) x (h : v * w.val * v⁻¹ ∈ S),
      columns w (points x) = columns ⟨v * w.val * v⁻¹, h⟩ x)
    (w : W) (x : U) :
    zeroExtend S (fun t => columns t (points x)) w =
      zeroExtend S (fun t => columns t x) (v * w * v⁻¹) := by
  classical
  by_cases hw : w ∈ S
  · have hc := (hstable v w).mpr hw
    simpa only [zeroExtend, dif_pos hw, dif_pos hc] using hcolumns ⟨w, hw⟩ x hc
  · have hc : v * w * v⁻¹ ∉ S := fun h => hw ((hstable v w).mp h)
    simp only [zeroExtend, dif_neg hw, dif_neg hc]

set_option pp.maxSteps 20000 in
#check original_coset_restriction
set_option pp.maxSteps 20000 in
#check original_projection_injective
set_option pp.maxSteps 20000 in
#check original_projection_eq
set_option pp.maxSteps 20000 in
#check original_projection_class
set_option pp.maxSteps 20000 in
#check original_columns_covariance
end Feit.E7D4OriginalFrobeniusCosetR51
