import Feit.E7OrderSixOriginalLabelsR48
import Feit.E7IsolatedJordanTransportR36

/-! Original component action on the SAME order-six A2 labels.
The factor-fixed case uses the actual preferred factor rows, whose signs
and unitary shifts are already inside those rows, and the actual coordinate
swap. The factor-swapped case reuses the generic shifted uniform theorem
on the actual unipotent pullback family. No finite centralizer product or
component-label/projection outcome is assumed. These lemmas are independent
of FamilySource, so they can fill its component field without circularity. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.E7OrderSixOriginalComponentProjectionR50
open E7OrderSixOriginalLabelsR48

/-- Literal preferred outer/middle/outer product row. -/
def fixedRow {A B : Type*} (outer : A2Label → A → ℂ)
    (middle : MiddleLabel → B → ℂ) (i : FactorFixedLabel)
    (w : A × B × A) : ℂ :=
  outer i.1 w.1 * middle i.2.1 w.2.1 * outer i.2.2 w.2.2

def swapCoordinates {A B : Type*} (w : A × B × A) : A × B × A :=
  (w.2.2,w.2.1,w.1)

theorem fixedRow_swap {A B : Type*} (outer : A2Label → A → ℂ)
    (middle : MiddleLabel → B → ℂ) (i : FactorFixedLabel) (w : A × B × A) :
    fixedRow outer middle i (swapCoordinates w) =
      fixedRow outer middle (component i) w := by
  unfold fixedRow swapCoordinates component
  dsimp only
  ac_rfl

/-- Universal component covariance and the original product-row dictionary
produce the selected component projection, including moving labels. -/
theorem original_fixed_component_projection
    {A B V : Type*} (projection : FactorFixedLabel → V → ℂ)
    (coordinates : V → A × B × A)
    (outer : A2Label → A → ℂ) (middle : MiddleLabel → B → ℂ)
    (hrows : ∀ i v, projection i v = fixedRow outer middle i (coordinates v))
    (label : FactorFixedLabel → FactorFixedLabel) (swap : V → V)
    (hcoordinates : ∀ v, coordinates (swap v) = swapCoordinates (coordinates v))
    (hcovariance : ∀ i v, projection (label i) v = projection i (swap v))
    (i : FactorFixedLabel) (v : V) :
    projection (label i) v = projection (component i) v := by
  rw [hcovariance,hrows,hcoordinates,fixedRow_swap,hrows]

/-- On the factor-swapped rational form, the component acts by the actual
field reindexing of the F-squared factor. Its Weyl element may be the
longest element; it must commute with the retained preferred shift. -/
theorem original_swapped_component_label
    {C U W : Type*} [Group C] [Group W] [Fintype W]
    (unipotent : FactorSwappedLabel → Irr C) (cover : U → C)
    (hres : Function.Injective (fun i => fun x => unipotent i (cover x)))
    (rho : FactorSwappedLabel → Irr W) (R : W → U → ℂ)
    (scale : FactorSwappedLabel → ℂ) (shift : W)
    (hformula : ∀ i x, unipotent i (cover x) =
      scale i * ∑ w : W, rho i (w * shift) * R w x)
    (label : Equiv.Perm FactorSwappedLabel) (a : U → U) (p : W)
    (hp : Commute p shift)
    (hcovariance : ∀ i x, unipotent (label i) (cover x) = unipotent i (cover (a x)))
    (htorus : ∀ w x, R w (a x) = R (p * w * p⁻¹) x)
    (i : FactorSwappedLabel) : label i = i :=
  E7IsolatedJordanTransportR36.uniform_label_fixed unipotent cover hres rho R scale shift
    hformula label a p hp hcovariance htorus i

set_option pp.maxSteps 20000 in
#check fixedRow
set_option pp.maxSteps 20000 in
#check swapCoordinates
set_option pp.maxSteps 20000 in
#check fixedRow_swap
set_option pp.maxSteps 20000 in
#check original_fixed_component_projection
set_option pp.maxSteps 20000 in
#check original_swapped_component_label
end Feit.E7OrderSixOriginalComponentProjectionR50
