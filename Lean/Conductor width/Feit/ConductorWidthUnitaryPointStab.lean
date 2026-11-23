import Feit.ConductorWidthUnitaryPointTransitive

/-! The original projective infinity stabilizer is exactly the products
of the explicit diagonal torus and the original Heisenberg subgroup.
The factorization is obtained by fixing the vector, not by an order input. -/

noncomputable section
namespace Feit.ConductorWidthUnitaryHeisenberg
open ConductorWidthUnitary QuadraticFiniteFieldTraceOneR2

variable (q : ℕ) [Fact q.Prime]

theorem torusElement_fixes_infinity (t : (QuadraticField q)ˣ) :
    torusElement q t • (none : ProjectivePoint q) = none := by
  change torusElement q t ∈ MulAction.stabilizer (reversingSU3 q) (none : ProjectivePoint q)
  apply (mem_infinity_stabilizer_iff q _).mpr
  let s : (QuadraticField q)ˣ := Units.mk0 ((frob q) t.val)⁻¹
    (inv_ne_zero ((map_ne_zero (frob q)).mpr t.ne_zero))
  refine ⟨s, ?_⟩
  apply Subtype.ext
  change (torusUnit q t).val.mulVec ![1, 0, 0] = ![s.val, 0, 0]
  exact torusUnit_first q t

theorem mem_projective_stabilizer_iff (hq : Admissible q) (g : reversingSU3 q) :
    g ∈ MulAction.stabilizer (reversingSU3 q) (none : ProjectivePoint q) ↔
      ∃ t : (QuadraticField q)ˣ, ∃ u : H q,
        g = torusElement q t * reversingHeisenberg q hq u := by
  constructor
  · intro hg
    obtain ⟨s, hs⟩ := (mem_infinity_stabilizer_iff q g).mp hg
    let t : (QuadraticField q)ˣ := Units.mk0 ((frob q) s.val)⁻¹
      (inv_ne_zero ((map_ne_zero (frob q)).mpr s.ne_zero))
    have ht : torusElement q t • infinityVector q 1 = infinityVector q s := by
      apply Subtype.ext
      change (torusUnit q t).val.mulVec ![1, 0, 0] = ![s.val, 0, 0]
      rw [torusUnit_first]
      simp [t, map_inv₀, frob_frob, -sigma_apply]
    have hh : (torusElement q t)⁻¹ * g ∈
        MulAction.stabilizer (reversingSU3 q) (infinityVector q 1) := by
      change ((torusElement q t)⁻¹ * g) • infinityVector q 1 = infinityVector q 1
      rw [mul_smul, hs, ← ht, inv_smul_smul]
    rw [reversing_stabilizer_eq_range q hq] at hh
    obtain ⟨u, hu⟩ := hh
    refine ⟨t, u, ?_⟩
    rw [hu, mul_inv_cancel_left]
  · rintro ⟨t, u, rfl⟩
    change (torusElement q t * reversingHeisenberg q hq u) •
      (none : ProjectivePoint q) = none
    rw [mul_smul, heisenberg_fixes_infinity q hq, torusElement_fixes_infinity]

end Feit.ConductorWidthUnitaryHeisenberg
