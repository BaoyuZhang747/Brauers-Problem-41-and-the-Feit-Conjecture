import Feit.ConductorWidthUnitaryMoves
import Feit.ConductorWidthUnitaryReverse
import Mathlib.GroupTheory.Index

/-! Genuine transitivity on the nonzero isotropic vectors. The transporters
are explicit products of the embedded Heisenberg group, a diagonal matrix,
and the rank-one Weyl matrix. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthUnitaryHeisenberg
open ConductorWidthUnitary QuadraticFiniteFieldTraceOneR2

variable (q : ℕ) [Fact q.Prime]

def weylElement : reversingSU3 q :=
  ⟨weylUnit q, (mem_reversingSU3 q _).mpr ⟨weylUnit_gram q, weylUnit_det q⟩⟩

def torusElement (s : (QuadraticField q)ˣ) : reversingSU3 q :=
  ⟨torusUnit q s, (mem_reversingSU3 q _).mpr ⟨torusUnit_gram q s, torusUnit_det q s⟩⟩

theorem torusUnit_last (s : (QuadraticField q)ˣ) :
    (torusUnit q s).val.mulVec ![0, 0, 1] = ![0, 0, s.val] := by
  ext i
  fin_cases i <;> simp [torusUnit, torusMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem exists_isotropic_transporter (hq : Admissible q) (v : IsotropicVector q) :
    ∃ g : reversingSU3 q, g • infinityVector q 1 = v := by
  obtain ⟨p, rfl⟩ := isotropicChartMap_surjective q v
  rcases p with s | ⟨s, p⟩
  · let t : (QuadraticField q)ˣ := Units.mk0 (frob q s.val)⁻¹
      (inv_ne_zero ((map_ne_zero (frob q)).mpr s.ne_zero))
    refine ⟨torusElement q t, ?_⟩
    apply Subtype.ext
    change (torusUnit q t).val.mulVec ![1, 0, 0] = ![s.val, 0, 0]
    rw [torusUnit_first]
    simp [t, map_inv₀, frob_frob, -sigma_apply]
  · let r : AffineChart q := ⟨(-frob q p.val.1, p.val.2), by
      simp only [map_neg, frob_frob, neg_mul, mul_neg, neg_neg]
      simpa only [mul_comm, neg_mul] using p.property⟩
    obtain ⟨u, ha, hb⟩ := chart_coordinates q hq r
    change entryA q u = -frob q p.val.1 at ha
    change entryB q u = p.val.2 at hb
    refine ⟨reversingHeisenberg q hq u * torusElement q s * weylElement q, ?_⟩
    apply Subtype.ext
    change ((matrixUnit q hq u).val * (torusUnit q s).val * (weylUnit q).val).mulVec
      ![1, 0, 0] = ![s.val * p.val.2, s.val * p.val.1, s.val]
    rw [← Matrix.mulVec_mulVec, weylUnit_first, ← Matrix.mulVec_mulVec, torusUnit_last]
    rw [matrixUnit_val]
    ext i
    fin_cases i <;>
      simp [rawMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ha, hb,
        frob_frob, -sigma_apply] <;> ring

theorem not_dvd_isotropicVector_card (hq : Admissible q) :
    ¬ q ∣ Nat.card (IsotropicVector q) := by
  rw [isotropicVector_card q hq]
  intro hd
  have hp : q.Prime := Fact.out
  rcases hp.dvd_mul.mp hd with h | h
  · have hq2 : 1 ≤ q ^ 2 := one_le_pow₀ hp.one_le
    have he : q ^ 2 - 1 + 1 = q ^ 2 := Nat.sub_add_cancel hq2
    have hsum : q ∣ q ^ 2 - 1 + 1 := by
      rw [he]
      exact dvd_pow_self q (by decide)
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left h).mpr (by simpa [Nat.add_comm] using hsum))
  · exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self q (by decide : 3 ≠ 0))).mpr
      (by simpa [Nat.add_comm] using h))

theorem isotropic_stabilizer_index (hq : Admissible q) :
    (MulAction.stabilizer (reversingSU3 q) (infinityVector q 1)).index =
      (q ^ 2 - 1) * (q ^ 3 + 1) := by
  have ho : MulAction.orbit (reversingSU3 q) (infinityVector q 1) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro v
    exact MulAction.mem_orbit_iff.mpr (exists_isotropic_transporter q hq v)
  rw [MulAction.index_stabilizer, ho, Set.ncard_univ, isotropicVector_card q hq]

end Feit.ConductorWidthUnitaryHeisenberg
