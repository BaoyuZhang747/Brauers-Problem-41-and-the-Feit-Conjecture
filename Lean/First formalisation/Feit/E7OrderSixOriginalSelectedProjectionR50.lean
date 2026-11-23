import Feit.E7OrderSixOriginalComponentProjectionR50

/-! Full selected-conjugator projection at the paired, component-fixed labels.
The original Weyl action is an inner reindexing followed by either identity
or the outer-factor swap. This is distinct from selectedOpposition alone.
Only universal projection covariance and literal factor-coordinate data are
inputs; the fixed-label projection is derived without a representative
commutation or a conjugation-label composition premise. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OrderSixOriginalSelectedProjectionR50
open E7OrderSixOriginalLabelsR48 E7OrderSixOriginalComponentProjectionR50

theorem original_selected_fixed_projection
    {A B W : Type*} [Group W]
    (projection : FactorFixedLabel → W → ℂ)
    (coordinates : W → A × B × A)
    (outer : A2Label → A → ℂ) (middle : MiddleLabel → B → ℂ)
    (hrows : ∀ i v, projection i v = fixedRow outer middle i (coordinates v))
    (swap : W → W)
    (hcoordinates : ∀ v, coordinates (swap v) = swapCoordinates (coordinates v))
    (hclass : ∀ i v p, projection i (p*v*p⁻¹)=projection i v)
    (label : FactorFixedLabel → FactorFixedLabel) (exchange : Bool) (p : W)
    (hcovariance : ∀ i v, projection (label i) v =
      projection i (p*(if exchange then swap v else v)*p⁻¹))
    (i : FactorFixedLabel) (hfixed : component i=i) (w0 v : W) :
    projection (label i) v = projection i (w0*v*w0⁻¹) := by
  calc
    projection (label i) v = projection i (if exchange then swap v else v) :=
      (hcovariance i v).trans (hclass i _ p)
    _ = projection i v := by
      cases exchange with
      | false => rfl
      | true =>
          change projection i (swap v)=projection i v
          rw [hrows,hcoordinates,fixedRow_swap,hfixed,hrows]
    _ = projection i (w0*v*w0⁻¹) := (hclass i v w0).symm

set_option pp.maxSteps 20000 in
#check original_selected_fixed_projection
end Feit.E7OrderSixOriginalSelectedProjectionR50
