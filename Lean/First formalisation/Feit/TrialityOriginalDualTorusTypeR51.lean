import Feit.SkewLeviActionRotation
import Mathlib.Tactic.Group

/-! The original first-to-last torus-type calculation on rational-lattice
automorphisms. Frobenius is invertible on this rational lattice. Inverses
here are automorphisms of X and never inverse morphisms of group schemes. -/
noncomputable section
namespace Feit.TrialityOriginalDualTorusTypeR51
open SkewLeviActionRotation
variable {X : Type*} [Group X] (r : ℕ) (tau psi : MulAut X)

def diagonal : MulAut (Fin (r+1) → X) :=
  MulEquiv.piCongrRight (fun _ : Fin (r+1) => psi)

def scale : MulAut (Fin (r+1) → X) :=
  MulEquiv.piCongrRight (fun j : Fin (r+1) => psi^j.val)

def actualCycle : MulAut (Fin (r+1) → X) :=
  rotation r tau * diagonal r psi

def firstSlot (w : MulAut X) : MulAut (Fin (r+1) → X) :=
  MulEquiv.piCongrRight (Fin.cases w (fun _ : Fin r => 1))

def lastSlot (w : MulAut X) : MulAut (Fin (r+1) → X) :=
  MulEquiv.piCongrRight (Fin.lastCases w (fun _ : Fin r => 1))

def dualWord (P w : MulAut X) : MulAut X := P * w⁻¹ * P⁻¹

theorem scale_first (x : Fin (r+1) → X) : scale r psi x 0 = x 0 := rfl

theorem scale_cycle (hcomm : Commute tau psi) :
    scale r psi * actualCycle r tau psi =
      rotation r (tau * psi^(r+1)) * scale r psi := by
  apply MulEquiv.ext
  intro x
  funext j
  cases j using Fin.lastCases with
  | last =>
    simp only [MulAut.mul_apply, scale, actualCycle, diagonal,
      MulEquiv.piCongrRight_apply, rotation_last, Fin.val_last, Fin.val_zero,
      pow_zero, MulAut.one_apply]
    have hm : psi^r * (tau * psi) = tau * psi^(r+1) := by
      rw [← mul_assoc, (hcomm.symm.pow_left r).eq, mul_assoc, ← pow_succ]
    simpa only [MulAut.mul_apply, pow_zero, MulAut.one_apply] using
      congrArg (fun a : MulAut X => a (x 0)) hm
  | cast j =>
    simp only [MulAut.mul_apply, scale, actualCycle, diagonal,
      MulEquiv.piCongrRight_apply, rotation_castSucc, Fin.val_castSucc, Fin.val_succ]
    rw [pow_succ, MulAut.mul_apply]

theorem scale_first_slot_commutes (w : MulAut X) :
    Commute (scale r psi) (firstSlot r w) := by
  apply MulEquiv.ext
  intro x
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => rfl

theorem dual_word_intertwines (P w : MulAut X) :
    dualWord P w * P = P * w⁻¹ := by
  simp only [dualWord, mul_assoc, inv_mul_cancel, mul_one]

theorem move_first_type_to_last (P w : MulAut X) :
    rotation r P * firstSlot r w⁻¹ * (rotation r P)⁻¹ =
      lastSlot r (dualWord P w) := by
  apply MulEquiv.ext
  intro x
  funext j
  cases j using Fin.lastCases with
  | last =>
    simp only [MulAut.mul_apply, rotation_last, firstSlot, lastSlot,
      MulEquiv.piCongrRight_apply, Fin.cases_zero, Fin.lastCases_last]
    change P (w⁻¹ ((rotation r P).symm x 0)) = (dualWord P w) (x (Fin.last r))
    rw [rotation_symm_zero]
    rfl
  | cast j =>
    simp only [MulAut.mul_apply, rotation_castSucc, firstSlot, lastSlot,
      MulEquiv.piCongrRight_apply, Fin.cases_succ, Fin.lastCases_castSucc, MulAut.one_apply]
    exact rotation_symm_succ r P x j

/-- Normalize the actual positive dual cycle and move the sole first-slot
type to the literal last slot, retaining the SAME P and w. -/
theorem original_normalized_type (hcomm : Commute tau psi) (w : MulAut X) :
    scale r psi * actualCycle r tau psi * firstSlot r w⁻¹ * (scale r psi)⁻¹ =
      lastSlot r (dualWord (tau * psi^(r+1)) w) * rotation r (tau * psi^(r+1)) := by
  rw [scale_cycle r tau psi hcomm]
  calc
    _ = rotation r (tau * psi^(r+1)) *
        (scale r psi * firstSlot r w⁻¹ * (scale r psi)⁻¹) := by group
    _ = rotation r (tau * psi^(r+1)) * firstSlot r w⁻¹ := by
      rw [(scale_first_slot_commutes r psi w⁻¹).eq]
      simp only [mul_assoc, mul_inv_cancel, mul_one]
    _ = _ := by
      have h := congrArg (fun a : MulAut (Fin (r+1) → X) => a * rotation r (tau * psi^(r+1)))
        (move_first_type_to_last r (tau * psi^(r+1)) w)
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using h

end Feit.TrialityOriginalDualTorusTypeR51
