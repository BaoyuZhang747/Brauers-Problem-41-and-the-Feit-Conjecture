import Feit.CarterLongestConjugationR15
import Feit.CarterRepresentativeDefectR15

/-! Lift the actual generated Weyl subgroup into the SAME Levi. The only local
input is membership of the selected simple lifts; the quotient kernel is the
original torus and its containment in the Levi removes every lift defect.
Actual simple-lift recognition is proved separately from the original BN data. -/
noncomputable section
namespace Feit.CarterNormalizerLeviMembershipR16
open CarterSplitRootCarrierR14 CarterLongestConjugationR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem quotient_mem_map_iff (L : Subgroup G) (hT : D.T ≤ L) (n : D.N) :
    QuotientGroup.mk' (D.B.subgroupOf D.N) n ∈
      (L.subgroupOf D.N).map (QuotientGroup.mk' (D.B.subgroupOf D.N)) ↔
      (n : G) ∈ L := by
  constructor
  · intro hn
    obtain ⟨m, hmL, hmq⟩ := Subgroup.mem_map.mp hn
    have ht : m⁻¹ * n ∈ D.B.subgroupOf D.N := by
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' (D.B.subgroupOf D.N) (m⁻¹ * n) = 1
      rw [map_mul, map_inv, hmq, inv_mul_cancel]
    have htT : ((m⁻¹ * n : D.N) : G) ∈ D.T :=
      ⟨ht, (m⁻¹ * n).property⟩
    have hm : (m : G) ∈ L := hmL
    have hp := L.mul_mem hm (hT htT)
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left] using hp
  · intro hn
    exact Subgroup.mem_map.mpr ⟨n, hn, rfl⟩

variable (K : Finset I)
  (hsimple : ∀ a ∈ K,
    C.representative (C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P a)) ∈ C.levi K)

include hsimple in
theorem subsystem_le_quotient_levi :
    subsystem C K ≤ ((C.levi K).subgroupOf D.N).map
      (QuotientGroup.mk' (D.B.subgroupOf D.N)) := by
  change Subgroup.closure {w | ∃ a ∈ K,
    w = C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P a)} ≤ _
  apply (Subgroup.closure_le _).2
  rintro w ⟨a, ha, rfl⟩
  exact Subgroup.mem_map.mpr
    ⟨C.lift (C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P a)),
      hsimple a ha, C.lift_quotient _⟩

include hsimple in
theorem normalizer_mem_levi (n : D.N)
    (hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n ∈ subsystem C K) :
    (n : G) ∈ C.levi K := by
  apply (quotient_mem_map_iff (C.levi K)
    (CarterRepresentativeDefectR15.torus_le_levi C K) n).mp
  exact subsystem_le_quotient_levi C K hsimple hn

include hsimple in
theorem representative_mem_levi (w : D.W) (hw : w ∈ subsystem C K) :
    C.representative w ∈ C.levi K := by
  apply normalizer_mem_levi C K hsimple (C.lift w)
  simpa only [C.lift_quotient] using hw

end Feit.CarterNormalizerLeviMembershipR16
