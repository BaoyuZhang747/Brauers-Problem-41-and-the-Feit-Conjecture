import Feit.CommonLift
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Action kernels are the actual centralizers

The conjugation equations and injective normal-group embedding in common-lift
data force the kernel/centralizer identifications. These are derived facts,
so a concrete matched-pair bridge need only identify the embedded subgroup.
-/

namespace Feit.CommonLift.Data

variable {V Ω : Type*} [Group V] [Group Ω]
variable {N U : Subgroup V} [N.Normal] {H : Subgroup Ω}
variable (D : Data N U H)

/-- The upper action kernel centralizes precisely the embedded normal group. -/
theorem actionOmega_kernel :
    D.actionOmega.ker = Subgroup.centralizer (D.embed.range : Set Ω) := by
  ext ω
  constructor
  · intro hω y hy
    obtain ⟨n, rfl⟩ := hy
    have hact : D.actionOmega ω = 1 := hω
    have heq : D.actionOmega ω n = n := by rw [hact]; rfl
    have hc := D.conjugationOmega ω n
    rw [heq] at hc
    exact (mul_inv_eq_iff_eq_mul.mp hc.symm).symm
  · intro hω
    apply MulEquiv.ext
    intro n
    apply D.embed_injective
    change D.embed (D.actionOmega ω n) = D.embed n
    rw [D.conjugationOmega]
    rw [← hω (D.embed n) ⟨n, rfl⟩, mul_inv_cancel_right]

/-- Identifying the normal image suffices to identify the concrete centralizer. -/
theorem actionOmega_kernel_of_range_eq (NΩ : Subgroup Ω) (h : D.embed.range = NΩ) :
    D.actionOmega.ker = Subgroup.centralizer (NΩ : Set Ω) := by
  rw [D.actionOmega_kernel, h]

/-- The original action kernel is the actual centralizer in V. -/
theorem actionV_kernel : D.actionV.ker = Subgroup.centralizer (N : Set V) := by
  ext v
  constructor
  · intro hv n hn
    have hact : D.actionV v = 1 := hv
    have heq := D.conjugationV v ⟨n, hn⟩
    rw [hact] at heq
    change n = v * n * v⁻¹ at heq
    exact (mul_inv_eq_iff_eq_mul.mp heq.symm).symm
  · intro hv
    apply MulEquiv.ext
    intro n
    apply Subtype.ext
    change (D.actionV v n : V) = (n : V)
    rw [D.conjugationV, ← hv (n : V) n.property, mul_inv_cancel_right]

end Feit.CommonLift.Data
