import Feit.HigherBSingletonUnequalRestrictionR56
import Feit.HigherBSingletonInvolutionJordanR56

/-! The SAME original unequal dual block parameter has order two.
The actual faithful matrix embedding transports its literal square and a
negative diagonal entry; no independent order-of-parameter premise remains.
The last theorem applies the retained Jordan/SV producer to that very y and
theta. Actual faithful dual-model identification, canonical Jordan/ordered
label applicability, Spin and cover trace remain explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.HigherBSingletonDualInvolutionR56
open Matrix HigherBSingletonUnequalRestrictionR56
open HigherBSingletonOrthogonalFieldModelR55 HigherBSingletonOriginalOmegaR55

theorem parameter_square (K : Type) [Field K] (u v : ℕ) :
    parameter K u v ^ 2 = 1 := by
  unfold parameter
  rw [pow_two, ← Matrix.blockDiagonal'_mul]
  calc
    _ = Matrix.blockDiagonal' (fun s : Bool =>
      (1 : Matrix (Fin (if s then 2*v else 2*u))
        (Fin (if s then 2*v else 2*u)) K)) := by
      congr 1
      funext s
      cases s <;> simp
    _ = 1 := Matrix.blockDiagonal'_one

/-- Faithfulness of the original dual matrix realization turns the literal
two-block calculation into the order of the SAME original parameter. -/
theorem original_order_two {K Dual : Type} [Field K] [Group Dual]
    (u v : ℕ) (huv : u < v) (hK2 : (2 : K) ≠ 0)
    (rep : Dual →* (Matrix (Σ s : Bool, Fin (if s then 2*v else 2*u))
      (Σ s : Bool, Fin (if s then 2*v else 2*u)) K)ˣ)
    (hrep : Function.Injective rep) (y : Dual)
    (hyMatrix : (rep y).val = parameter K u v) : orderOf y = 2 := by
  apply orderOf_eq_prime
  · apply hrep
    apply Units.ext
    simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one,
      hyMatrix] using parameter_square K u v
  · intro hy
    have hm : parameter K u v = 1 := by
      rw [← hyMatrix, hy, map_one, Units.val_one]
    have hv : 0 < 2*v := by omega
    have hn : (-1 : K) = 1 := by
      simpa [parameter, Matrix.blockDiagonal'_apply_eq] using
        congrArg (fun A => A ⟨true, ⟨0, hv⟩⟩ ⟨true, ⟨0, hv⟩⟩) hm
    apply hK2
    have hh := congrArg (fun x : K => (1 : K) + x) hn
    simpa only [add_neg_cancel, ← two_mul, mul_one] using hh.symm

variable (p : ℕ) [Fact p.Prime]
  (k : Type) [Field k] [Finite k] [CharP k p]
  [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k] (n : ℕ)

local notation "D0" => normal k n (ZMod p)
local notation "phi0" => phi k n (ZMod p)

/-- The literal dual parameter supplies the involution hypothesis to the
accepted SAME-character rationality and positive-field-fixation producer. -/
theorem original_character_fields
    (hodd : p ≠ 2) {K Dual Labels : Type} [Field K] [Group Dual]
    (u v : ℕ) (huv : u < v) (hK2 : (2 : K) ≠ 0)
    (rep : Dual →* (Matrix (Σ s : Bool, Fin (if s then 2*v else 2*u))
      (Σ s : Bool, Fin (if s then 2*v else 2*u)) K)ˣ)
    (hrep : Function.Injective rep) (y : Dual)
    (hyMatrix : (rep y).val = parameter K u v)
    (jordan : B3ConnectedOriginalJordanR50.Source (I := Labels) y
      (MulAut.conjNormal phi0))
    (label : Labels) (theta : Irr D0) (hJordan : jordan.character label = theta) :
    theta.field = ⊥ ∧ ∀ z : D0, theta (MulAut.conjNormal phi0 z) = theta z := by
  exact HigherBSingletonInvolutionJordanR56.involution_character_fields p k n hodd
    y (original_order_two u v huv hK2 rep hrep y hyMatrix) jordan label theta hJordan

end Feit.HigherBSingletonDualInvolutionR56
