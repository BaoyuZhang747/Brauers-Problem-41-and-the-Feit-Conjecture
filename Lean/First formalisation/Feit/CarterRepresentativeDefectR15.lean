import Feit.CarterSplitRootCarrierR14
import Feit.CarterRepresentativeChangeR14

/-! Actual torus defects for representatives in the SAME normalizer quotient.
The chosen section need not be multiplicative. Literal powers and arbitrary
normalizer lifts are compared by their actual quotient values; the coinduced
representative-change formula retains the resulting original source matrix. -/
noncomputable section
namespace Feit.CarterRepresentativeDefectR15
open CarterSplitRootCarrierR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem torus_le_levi (J : Finset I) : D.T ≤ C.levi J := le_sup_left

theorem torus_le_parabolic (J : Finset I) : D.T ≤ C.parabolic b J :=
  (torus_le_levi C J).trans le_sup_left

theorem exists_torus_factor (a : D.N) (w : D.W)
    (ha : QuotientGroup.mk' (D.B.subgroupOf D.N) a = w) :
    ∃ t : D.T, (a : G) = C.representative w * (t : G) := by
  have ht : (C.lift w)⁻¹ * a ∈ D.B.subgroupOf D.N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' (D.B.subgroupOf D.N) ((C.lift w)⁻¹ * a) = 1
    rw [map_mul, map_inv, C.lift_quotient, ha, inv_mul_cancel]
  refine ⟨⟨((C.lift w)⁻¹ * a : D.N), ⟨ht, ((C.lift w)⁻¹ * a).property⟩⟩, ?_⟩
  change (a : G) = (C.lift w : G) * ((C.lift w : G)⁻¹ * (a : G))
  exact (mul_inv_cancel_left _ _).symm

theorem exists_power_torus_factor (u : D.W) (r : ℕ) :
    ∃ t : D.T, C.representative u ^ r = C.representative (u ^ r) * (t : G) := by
  have hq : QuotientGroup.mk' (D.B.subgroupOf D.N) (C.lift u ^ r) = u ^ r := by
    rw [map_pow, C.lift_quotient]
  simpa only [RootCoordinates.representative, Subgroup.coe_pow] using
    exists_torus_factor C (C.lift u ^ r) (u ^ r) hq

theorem power_mem_torus (u : D.W) (r : ℕ) (hu : u ^ r = 1) :
    C.representative u ^ r ∈ D.T := by
  have ht : C.lift u ^ r ∈ D.B.subgroupOf D.N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' (D.B.subgroupOf D.N) (C.lift u ^ r) = 1
    rw [map_pow, C.lift_quotient, hu]
  exact ⟨ht, (C.lift u ^ r).property⟩

theorem power_mem_levi (J : Finset I) (u : D.W) (r : ℕ) (hu : u ^ r = 1) :
    C.representative u ^ r ∈ C.levi J :=
  torus_le_levi C J (power_mem_torus C u r hu)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem theta_power_representative (J : Finset I)
    (ρP : Representation K (C.parabolic b J) V) (u : D.W) (r : ℕ) :
    ∃ t : D.T, C.representative u ^ r = C.representative (u ^ r) * (t : G) ∧
      ∀ (f : Representation.coindV (C.parabolic b J).subtype ρP) (x : G),
        RadicalAverageTranslationR14.theta (K := K) (C.radical b J)
            (C.representative u ^ r) f.val x =
          ρP (Subgroup.inclusion (torus_le_parabolic C J) t⁻¹)
            (RadicalAverageTranslationR14.theta (K := K) (C.radical b J)
              (C.representative (u ^ r)) f.val x) := by
  obtain ⟨t, ht⟩ := exists_power_torus_factor C u r
  refine ⟨t, ht, ?_⟩
  intro f x
  rw [ht]
  exact CarterRepresentativeChangeR14.theta_right_source (C.parabolic b J) ρP
    (C.radical b J) (C.representative (u ^ r))
    (Subgroup.inclusion (torus_le_parabolic C J) t) f x

end Feit.CarterRepresentativeDefectR15
