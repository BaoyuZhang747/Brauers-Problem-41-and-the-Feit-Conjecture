import Feit.ConductorWidthUnitaryCentralTorus
import Feit.ConductorWidthUnitaryPointStab

/-! The actual central root subgroup is abelian, fixes projective infinity,
and is normalized by its full stabilizer. No parabolic classification input. -/

noncomputable section
namespace Feit.ConductorWidthUnitaryHeisenberg
open ConductorWidthUnitary
variable (q : ℕ) [Fact q.Prime]

instance centralRootImage_isMulCommutative (hq : Admissible q) :
    IsMulCommutative (centralRootImage q hq) where
  is_comm := ⟨centralRootImage_commutes q hq⟩

theorem centralRootImage_le_infinity_stabilizer (hq : Admissible q) :
    centralRootImage q hq ≤
      MulAction.stabilizer (reversingSU3 q) (none : ProjectivePoint q) := by
  rintro g ⟨c, hc, rfl⟩
  exact heisenberg_fixes_infinity q hq c

theorem central_generator_mem_image (hq : Admissible q) :
    reversingHeisenberg q hq (centralGenerator q).val ∈ centralRootImage q hq :=
  ⟨(centralGenerator q).val, (centralGenerator q).property, rfl⟩

theorem heisenberg_conjugate_central (hq : Admissible q) (u : H q) (c : C q) :
    reversingHeisenberg q hq u * reversingHeisenberg q hq c.val *
      (reversingHeisenberg q hq u)⁻¹ = reversingHeisenberg q hq c.val := by
  rw [← map_inv, ← map_mul, ← map_mul, central_commutes c u,
    mul_assoc, mul_inv_cancel, mul_one]

theorem stabilizer_conjugate_central_mem (hq : Admissible q)
    (g : reversingSU3 q)
    (hg : g ∈ MulAction.stabilizer (reversingSU3 q) (none : ProjectivePoint q))
    (a : reversingSU3 q) (ha : a ∈ centralRootImage q hq) :
    g * a * g⁻¹ ∈ centralRootImage q hq := by
  obtain ⟨t, u, rfl⟩ := (mem_projective_stabilizer_iff q hq g).mp hg
  obtain ⟨c, hc, rfl⟩ := ha
  have he : (torusElement q t * reversingHeisenberg q hq u) *
      reversingHeisenberg q hq c * (torusElement q t * reversingHeisenberg q hq u)⁻¹ =
      torusElement q t * reversingHeisenberg q hq c * (torusElement q t)⁻¹ := by
    rw [mul_inv_rev]
    calc
      _ = torusElement q t * (reversingHeisenberg q hq u *
          reversingHeisenberg q hq c * (reversingHeisenberg q hq u)⁻¹) *
          (torusElement q t)⁻¹ := by simp only [mul_assoc]
      _ = _ := by rw [heisenberg_conjugate_central q hq u (⟨c, hc⟩ : C q)]
  rw [he]
  exact torus_conjugate_central_mem q hq t ⟨c, hc⟩

theorem infinity_stabilizer_le_normalizer (hq : Admissible q) :
    MulAction.stabilizer (reversingSU3 q) (none : ProjectivePoint q) ≤
      Subgroup.normalizer (centralRootImage q hq : Set (reversingSU3 q)) := by
  intro g hg
  apply Subgroup.mem_normalizer_iff.mpr
  intro a
  constructor
  · exact stabilizer_conjugate_central_mem q hq g hg a
  · intro ha
    have h := stabilizer_conjugate_central_mem q hq g⁻¹
      ((MulAction.stabilizer (reversingSU3 q) (none : ProjectivePoint q)).inv_mem hg)
      (g * a * g⁻¹) ha
    simpa only [inv_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using h

end Feit.ConductorWidthUnitaryHeisenberg
