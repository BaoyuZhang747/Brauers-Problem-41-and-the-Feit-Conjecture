import Feit.PairedLeftCorrectionR7

/-! Full power membership after LEFT multiplication inside a normalized
subgroup. This retains the actual group element, not its inner action. -/
noncomputable section
namespace Feit.LeftNormalizerPowerR7
variable {G : Type*} [Group G]

theorem power_defect_mem (M : Subgroup G) (a l : G) (hl : l∈M)
    (ha : a∈Subgroup.normalizer (M : Set G)) (k : ℕ) :
    (l*a)^k*(a^k)⁻¹∈M := by
  induction k with
  | zero => simpa only [pow_zero,inv_one,mul_one] using M.one_mem
  | succ k ih =>
    have hc := (Subgroup.mem_normalizer_iff.mp ha _).mp ih
    have hh := M.mul_mem hl hc
    have he : (l*a)^(k+1)*(a^(k+1))⁻¹=l*(a*((l*a)^k*(a^k)⁻¹)*a⁻¹) := by
      rw [pow_succ',pow_succ']
      group
    rw [he]
    exact hh

theorem power_mem (M : Subgroup G) (a l : G) (hl : l∈M)
    (ha : a∈Subgroup.normalizer (M : Set G)) (k : ℕ) (hp : a^k∈M) :
    (l*a)^k∈M := by
  have hh := M.mul_mem (power_defect_mem M a l hl ha k) hp
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using hh

end Feit.LeftNormalizerPowerR7
