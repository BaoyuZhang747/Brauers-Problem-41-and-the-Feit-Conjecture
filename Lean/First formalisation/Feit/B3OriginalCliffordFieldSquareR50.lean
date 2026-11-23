import Feit.B3PerfectQuotientActionsR44

/-! The original Spin/vector projection commutes with the SAME coefficient
Frobenius (and likewise with the prescribed orthogonal diagonal actor).
The inputs are the literal Clifford conjugation formula, the vector inclusion,
and the definitions of the two actions in that one model. The desired square
on Spin and Omega is derived, not supplied. Grove's Clifford universal property
and natural vector representation supply the original model; its geometric
and finite-field applicability remains recorded separately. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3OriginalCliffordFieldSquareR50

variable {N S C V : Type*} [Group N] [Group S] [Ring C]
  (pi : N →* S) (clifford : N →* Cˣ)
  (vector : V → C) (hvector : Function.Injective vector)
  (action : S →* Equiv.Perm V) (hfaithful : Function.Injective action)
  (hprojection : ∀ n v, vector (action (pi n) v) =
    (clifford n : C) * vector v * (clifford (n⁻¹) : C))
  (coefficient : C ≃+* C) (fieldVector : Equiv.Perm V)
  (hcoefficient : ∀ v, coefficient (vector v) = vector (fieldVector v))
  (phi : MulAut N) (phiS : MulAut S)
  (hrestriction : ∀ n, coefficient (clifford n : C) = (clifford (phi n) : C))
  (hcoordinate : ∀ s v, action (phiS s) (fieldVector v) =
    fieldVector (action s v))

include hvector hfaithful hprojection hcoefficient hrestriction hcoordinate in
theorem original_field_square (n : N) : pi (phi n) = phiS (pi n) := by
  apply hfaithful
  ext w
  obtain ⟨v, rfl⟩ := fieldVector.surjective w
  apply hvector
  calc
    vector (action (pi (phi n)) (fieldVector v)) =
        (clifford (phi n) : C) * vector (fieldVector v) *
          (clifford ((phi n)⁻¹) : C) := hprojection (phi n) (fieldVector v)
    _ = coefficient ((clifford n : C) * vector v * (clifford (n⁻¹) : C)) := by
      rw [map_mul, map_mul, hrestriction, hrestriction, hcoefficient, map_inv phi]
    _ = coefficient (vector (action (pi n) v)) :=
      congrArg coefficient (hprojection n v).symm
    _ = vector (fieldVector (action (pi n) v)) := hcoefficient _
    _ = vector (action (phiS (pi n)) (fieldVector v)) :=
      congrArg vector (hcoordinate (pi n) v).symm

set_option pp.maxSteps 20000 in
#check original_field_square
end Feit.B3OriginalCliffordFieldSquareR50
