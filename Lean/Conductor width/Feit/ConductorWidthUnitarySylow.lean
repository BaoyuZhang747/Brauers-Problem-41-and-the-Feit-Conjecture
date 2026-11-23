import Feit.ConductorWidthUnitaryTransitive
import Feit.ConductorWidthUnitaryStabilizer
import Feit.ConductorWidthUnitaryReverseEquiv
import Mathlib.GroupTheory.Sylow

/-! The original embedded Heisenberg group is a genuine Sylow subgroup
of the original standard SU3. Its index and the full group order follow
from the explicit isotropic action; neither is a supplied reference input. -/

noncomputable section
namespace Feit.ConductorWidthUnitaryHeisenberg
open ConductorWidthUnitary

variable (q : ℕ) [Fact q.Prime]

theorem image_index (hq : Admissible q) :
    (image q hq).index = (q ^ 2 - 1) * (q ^ 3 + 1) := by
  rw [← reversingHeisenberg_index, ← reversing_stabilizer_eq_range]
  exact isotropic_stabilizer_index q hq

theorem not_dvd_image_index (hq : Admissible q) : ¬ q ∣ (image q hq).index := by
  rw [image_index]
  have h := not_dvd_isotropicVector_card q hq
  rwa [isotropicVector_card q hq] at h

theorem image_isPGroup (hq : Admissible q) : IsPGroup q (image q hq) :=
  IsPGroup.of_card (image_card q hq)

def imageSylow (hq : Admissible q) : Sylow q (SU3 q) :=
  (image_isPGroup q hq).toSylow (not_dvd_image_index q hq)

@[simp] theorem imageSylow_coe (hq : Admissible q) :
    (imageSylow q hq : Subgroup (SU3 q)) = image q hq := rfl

theorem original_SU3_card (hq : Admissible q) :
    Nat.card (SU3 q) = q ^ 3 * (q ^ 3 + 1) * (q ^ 2 - 1) := by
  rw [← (image q hq).card_mul_index, image_card, image_index]
  ring

end Feit.ConductorWidthUnitaryHeisenberg
