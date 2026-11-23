import Feit.E7OrderFourOriginalLabelsR46
import Feit.E7IsolatedJordanTransportR36

/-! Literal original A3 x A3 x A1 component rows. The two A3 rows carry
all their preferred signs and split/unitary shifts before this calculation.
This module is independent of FamilySource: raw product-row/coordinate
covariance derives the component projection. On the swapped rational form,
use the actual unipotent pullback and shifted Weyl reindexing; no finite
centralizer product or covering surjectivity is inferred. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.E7OrderFourOriginalComponentProjectionR50
open E7OrderFourOriginalLabelsR46

def splitRow {A B : Type*} (a3 : A3Label → A → ℂ)
    (a1 : A1Label → B → ℂ) (i : SplitLabel) (w : A × A × B) : ℂ :=
  a3 i.1 w.1 * a3 i.2.1 w.2.1 * a1 i.2.2 w.2.2

def swapCoordinates {A B : Type*} (w : A × A × B) : A × A × B :=
  (w.2.1, w.1, w.2.2)

theorem splitRow_swap {A B : Type*} (a3 : A3Label → A → ℂ)
    (a1 : A1Label → B → ℂ) (i : SplitLabel) (w : A × A × B) :
    splitRow a3 a1 i (swapCoordinates w) =
      splitRow a3 a1 (component i) w := by
  unfold splitRow swapCoordinates component
  dsimp only
  ac_rfl

theorem original_split_component_projection
    {A B V : Type*} (projection : SplitLabel → V → ℂ)
    (coordinates : V → A × A × B)
    (a3 : A3Label → A → ℂ) (a1 : A1Label → B → ℂ)
    (hrows : ∀ i v, projection i v = splitRow a3 a1 i (coordinates v))
    (label : SplitLabel → SplitLabel) (swap : V → V)
    (hcoordinates : ∀ v, coordinates (swap v) = swapCoordinates (coordinates v))
    (hcovariance : ∀ i v, projection (label i) v = projection i (swap v))
    (i : SplitLabel) (v : V) :
    projection (label i) v = projection (component i) v := by
  rw [hcovariance, hrows, hcoordinates, splitRow_swap, hrows]

/-- The actual field action on the F-squared A3 factor may reindex by its
longest element. It must commute with the preferred retained shift. -/
theorem original_twisted_component_label
    {C U W : Type*} [Group C] [Group W] [Fintype W]
    (unipotent : TwistedLabel → Irr C) (cover : U → C)
    (hres : Function.Injective (fun i => fun x => unipotent i (cover x)))
    (rho : TwistedLabel → Irr W) (R : W → U → ℂ)
    (scale : TwistedLabel → ℂ) (shift : W)
    (hformula : ∀ i x, unipotent i (cover x) =
      scale i * ∑ w : W, rho i (w * shift) * R w x)
    (label : Equiv.Perm TwistedLabel) (a : U → U) (p : W)
    (hp : Commute p shift)
    (hcovariance : ∀ i x, unipotent (label i) (cover x) = unipotent i (cover (a x)))
    (htorus : ∀ w x, R w (a x) = R (p * w * p⁻¹) x)
    (i : TwistedLabel) : label i = i :=
  E7IsolatedJordanTransportR36.uniform_label_fixed unipotent cover hres rho R scale shift
    hformula label a p hp hcovariance htorus i

set_option pp.maxSteps 20000
#check splitRow
#check swapCoordinates
#check splitRow_swap
#check original_split_component_projection
#check original_twisted_component_label
end Feit.E7OrderFourOriginalComponentProjectionR50
