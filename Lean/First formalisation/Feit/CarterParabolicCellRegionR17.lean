import Feit.CarterBruhatSeparationR17
import Feit.CarterParabolicGenerationR17
import Feit.CarterNormalizerLeviMembershipR16

/-! Unions of actual B double cosets whose Weyl labels are closed under
the selected simple reflections are preserved by the original parabolic.
All lift defects remain in the actual torus. -/
noncomputable section
namespace Feit.CarterParabolicCellRegionR17
open CarterSplitRootCarrierR14 CarterLongestConjugationR15 CarterOriginalBaseFactProposalsR14
open CoinducedDoubleCosetDecompositionR16 CarterBruhatSeparationR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

def region (F : D.W → Prop) (g : G) : Prop :=
  ∃ w, F w ∧ cellOf D.B g = cellOf D.B (C.representative w)

def leftPreserver (S : G → Prop) : Subgroup G where
  carrier := {a | ∀ g, S (a * g) ↔ S g}
  one_mem' := by intro g; simp only [one_mul]
  mul_mem' := by
    intro a d ha hd g
    rw [mul_assoc]
    exact (ha (d * g)).trans (hd g)
  inv_mem' := by
    intro a ha g
    simpa only [mul_inv_cancel_left] using (ha (a⁻¹ * g)).symm

theorem region_B_mul_iff (F : D.W → Prop) (a : D.B) (g : G) :
    region C F ((a : G) * g) ↔ region C F g := by
  simp only [region, cellOf_left]

theorem cell_inv (g : G) (w : D.W)
    (hg : cellOf D.B g = cellOf D.B (C.representative w)) :
    cellOf D.B g⁻¹ = cellOf D.B (C.representative w⁻¹) := by
  obtain ⟨a, d, rfl⟩ := (cell_eq_iff D.B _ _).mp hg
  have hi : cellOf D.B (((a : G) * C.representative w * (d : G))⁻¹) =
      cellOf D.B ((C.representative w)⁻¹) := by
    apply (cell_eq_iff D.B _ _).mpr
    exact ⟨d⁻¹, a⁻¹, by simp only [mul_inv_rev, Subgroup.coe_inv, mul_assoc]⟩
  exact hi.trans (cell_lift C (C.lift w)⁻¹ w⁻¹ (by rw [map_inv, C.lift_quotient]))

theorem region_inv (F : D.W → Prop) (g : G) (hg : region C F g) :
    region C (fun w => F w⁻¹) g⁻¹ := by
  obtain ⟨w, hw, he⟩ := hg
  exact ⟨w⁻¹, by simpa only [inv_inv] using hw, cell_inv C g w he⟩

variable {p : ℕ} (hBN : SplitBNAxioms C p)

include hBN in
theorem region_simple_mul (F : D.W → Prop) (i : b.support)
    (hF : ∀ w, F w → F (C.coxeter.simple i * w)) (g : G)
    (hg : region C F g) : region C F (C.representative (C.coxeter.simple i) * g) := by
  obtain ⟨w, hw, he⟩ := hg
  rcases simple_mul_cell C hBN i w g he with h | h
  · exact ⟨_, hF w hw, h⟩
  · exact ⟨w, hw, h⟩

include hBN in
theorem region_simple_mul_iff (F : D.W → Prop) (i : b.support)
    (hF : ∀ w, F w → F (C.coxeter.simple i * w)) (g : G) :
    region C F (C.representative (C.coxeter.simple i) * g) ↔ region C F g := by
  constructor
  · intro hg
    have hh := region_simple_mul C hBN F i hF _ hg
    have hsq : C.representative (C.coxeter.simple i) *
        C.representative (C.coxeter.simple i) ∈ D.B := by
      have hq : QuotientGroup.mk' (D.B.subgroupOf D.N)
          (C.lift (C.coxeter.simple i) * C.lift (C.coxeter.simple i)) = 1 := by
        rw [map_mul, C.lift_quotient, C.coxeter.simple_mul_simple_self]
      have hb : C.lift (C.coxeter.simple i) * C.lift (C.coxeter.simple i) ∈
          D.B.subgroupOf D.N :=
        (QuotientGroup.eq_one_iff (N := D.B.subgroupOf D.N) _).mp hq
      exact hb
    apply (region_B_mul_iff C F ⟨_, hsq⟩ g).mp
    simpa only [mul_assoc] using hh
  · exact region_simple_mul C hBN F i hF g

theorem representative_mem_of_simple (J : Finset I) (hJ : J ⊆ b.support)
    (H : Subgroup G) (hB : D.B ≤ H)
    (hs : ∀ i : b.support, (i : I) ∈ J → C.representative (C.coxeter.simple i) ∈ H)
    (w : D.W) (hw : w ∈ subsystem C J) : C.representative w ∈ H := by
  have hsub : subsystem C J ≤ (H.subgroupOf D.N).map
      (QuotientGroup.mk' (D.B.subgroupOf D.N)) := by
    change Subgroup.closure {w | ∃ a ∈ J,
      w = C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P a)} ≤ _
    apply (Subgroup.closure_le _).2
    rintro z ⟨a, ha, rfl⟩
    let i : b.support := ⟨a, hJ ha⟩
    have he : C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P a) =
        C.coxeter.simple i := by
      apply C.rootWeyl.injective
      rw [MulEquiv.apply_symm_apply, C.simple_compat]
    apply Subgroup.mem_map.mpr
    refine ⟨C.lift (C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P a)), ?_, C.lift_quotient _⟩
    change C.representative (C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P a)) ∈ H
    rw [he]
    exact hs i ha
  apply (CarterNormalizerLeviMembershipR16.quotient_mem_map_iff H
    ((show D.T ≤ D.B from inf_le_left).trans hB) (C.lift w)).mp
  simpa only [C.lift_quotient] using hsub hw

variable (hproduct : ReducedWordProduct C) (hroot : RootTransporterCorrespondence C)

include hBN hproduct hroot in
theorem parabolic_mul_region (J : Finset I) (hJ : J ⊆ b.support)
    (F : D.W → Prop)
    (hF : ∀ i : b.support, (i : I) ∈ J → ∀ w, F w → F (C.coxeter.simple i * w))
    (a : C.parabolic b J) (g : G) (hg : region C F g) :
    region C F ((a : G) * g) := by
  let H := leftPreserver (region C F)
  have hB : D.B ≤ H := by
    intro x hx g
    exact region_B_mul_iff C F ⟨x, hx⟩ g
  have hs (i : b.support) (hi : (i : I) ∈ J) :
      C.representative (C.coxeter.simple i) ∈ H := by
    intro g
    exact region_simple_mul_iff C hBN F i (hF i hi) g
  have hP := CarterParabolicGenerationR17.parabolic_le_of_B_and_subsystem
    C hBN hproduct hroot J hJ H hB (representative_mem_of_simple C J hJ H hB hs)
  exact (hP a.property g).mpr hg

include hBN hproduct hroot in
theorem region_mul_parabolic (J : Finset I) (hJ : J ⊆ b.support)
    (F : D.W → Prop)
    (hF : ∀ i : b.support, (i : I) ∈ J → ∀ w, F w → F (w * C.coxeter.simple i))
    (g : G) (a : C.parabolic b J) (hg : region C F g) :
    region C F (g * (a : G)) := by
  have hFi : ∀ i : b.support, (i : I) ∈ J → ∀ w, F w⁻¹ →
      F (C.coxeter.simple i * w)⁻¹ := by
    intro i hi w hw
    simpa only [mul_inv_rev, C.coxeter.inv_simple] using hF i hi w⁻¹ hw
  have hi := parabolic_mul_region C hBN hproduct hroot J hJ
    (fun w => F w⁻¹) hFi a⁻¹ g⁻¹ (region_inv C F g hg)
  have hh := region_inv C (fun w => F w⁻¹) _ hi
  simpa only [Subgroup.coe_inv, mul_inv_rev, inv_inv] using hh

end Feit.CarterParabolicCellRegionR17
