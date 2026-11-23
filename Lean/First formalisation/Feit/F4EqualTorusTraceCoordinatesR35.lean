import Feit.F4EqualTorusStabilizerR35

/-! The normalized torus sum in the original raw trace uses the same
finite torus, expressed in the original or product fixed-point coordinates.
The integrand includes the already constructed character and trace; this
transport introduces neither a trace identity nor an inversion step. -/
noncomputable section
open scoped Classical BigOperators
set_option Elab.async false
namespace Feit.F4EqualTorusTraceCoordinatesR35
open F4EqualTorusStabilizerR35

variable {S M K : Type} [Group S] [CommGroup M] [Group K]
  [Finite S] [Finite M] [Finite K]
  (a : K →* MulAut S) (b : K →* MulAut M)

local instance torusFintype : Fintype (torus a b) := Fintype.ofFinite _

/-- Reindex the literal normalized torus trace through its actual coordinates. -/
theorem normalized_sum_reindex {P : Type} [Fintype P]
    (e : P ≃ M) (integrand : torus a b → ℂ) :
    (Nat.card (torus a b) : ℂ)⁻¹ * ∑ z : torus a b, integrand z =
      (Nat.card P : ℂ)⁻¹ * ∑ x : P, integrand (torusEquiv a b (e x)) := by
  let coord : P ≃ torus a b := e.trans (torusEquiv a b).toEquiv
  have hcard : Nat.card P = Nat.card (torus a b) := Nat.card_congr coord
  rw [← hcard]
  congr 1
  exact (Fintype.sum_equiv coord _ _ (fun _ => rfl)).symm

end Feit.F4EqualTorusTraceCoordinatesR35
