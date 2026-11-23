import Feit.CarterBruhatCoverageR15
import Feit.CarterOriginalIndexR15
import Feit.CarterLiftAveragesR15

/-! The normalizer of the original U, from actual inversion products and the
same finite-field root parameters. No Sylow or local Levi conclusion is assumed. -/
noncomputable section
namespace Feit.CarterUnipotentNormalizerR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hproduct : ReducedWordProduct C)

include pin hproduct in
theorem inversion_one_eq_bot : C.inversionU 1 = ⊥ := by
  apply (C.inversionU 1).eq_bot_iff_card.mpr
  rw [CarterOriginalIndexR15.inversion_card C pin hproduct,
    C.coxeter.length_one, pow_zero]

include pin hproduct in
theorem U_inf_negativeU : D.U ⊓ C.negativeU = ⊥ := by
  simpa only [RootCoordinates.inversionU, RootCoordinates.negativeU, RootCoordinates.representative,
    C.lift_one, Subgroup.coe_one, mul_one] using inversion_one_eq_bot C pin hproduct

include pin hproduct in
theorem inversion_eq_bot_of_normalizes (w : D.W)
    (hw : C.representative w ∈ Subgroup.normalizer D.U) : C.inversionU w = ⊥ := by
  have hwi : (C.representative w)⁻¹ ∈ Subgroup.normalizer (D.U : Set G) :=
    (Subgroup.normalizer (D.U : Set G)).inv_mem hw
  have hi : C.conjugate (C.representative w)⁻¹ D.U = D.U :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp hwi
  calc
    C.inversionU w = D.U ⊓ C.conjugate (C.representative w)⁻¹ C.negativeU := by
      change D.U ⊓ C.conjugate
        (C.representative C.longest * C.representative w)⁻¹ D.U = _
      rw [mul_inv_rev, CarterMovingRootGroupsR15.conjugate_mul]
      rfl
    _ = C.conjugate (C.representative w)⁻¹ (D.U ⊓ C.negativeU) := by
      unfold RootCoordinates.conjugate at hi ⊢
      rw [Subgroup.map_inf _ _ _ (MulAut.conj (C.representative w)⁻¹).injective, hi]
    _ = ⊥ := by
      rw [U_inf_negativeU C pin hproduct]
      exact Subgroup.map_bot _

variable {p : ℕ} (hBN : SplitBNAxioms C p)

include pin hproduct hBN in
theorem quotient_eq_one_of_normalizes_U (n : D.N)
    (hn : (n : G) ∈ Subgroup.normalizer D.U) :
    QuotientGroup.mk' (D.B.subgroupOf D.N) n = 1 := by
  let w := QuotientGroup.mk' (D.B.subgroupOf D.N) n
  have he : C.conjugate (C.representative w) D.U = D.U :=
    (CarterLiftAveragesR15.conjugate_lift C D.U
      (CarterMovingRootGroupsR15.torus_le_normalizer_U C hBN) n w rfl).symm.trans
      (Subgroup.mem_normalizer_iff_map_conj_eq.mp hn)
  have hb := inversion_eq_bot_of_normalizes C pin hproduct w
    (Subgroup.mem_normalizer_iff_map_conj_eq.mpr he)
  have hc : Fintype.card k ^ C.coxeter.length w = 1 := by
    rw [← CarterOriginalIndexR15.inversion_card C pin hproduct w, hb]
    exact Subgroup.card_bot
  apply C.coxeter.length_eq_zero_iff.mp
  by_contra hz
  have hlt : 1 < Fintype.card k ^ C.coxeter.length w :=
    one_lt_pow' Fintype.one_lt_card hz
  exact (ne_of_gt hlt) hc

include pin hproduct hBN in
theorem normalizer_U_eq_B : Subgroup.normalizer D.U = D.B := by
  have hB : D.B ≤ Subgroup.normalizer D.U :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hBN.U_le_B).mp hBN.U_normal
  apply le_antisymm _ hB
  intro g hg
  obtain ⟨n, a, d, hval⟩ := CarterBruhatCoverageR15.bruhat_coverage C hBN g
  have hn : (n : G) ∈ Subgroup.normalizer D.U := by
    have haN : (a : G)⁻¹ ∈ Subgroup.normalizer (D.U : Set G) :=
      (Subgroup.normalizer (D.U : Set G)).inv_mem (hB a.property)
    have hdN : (d : G)⁻¹ ∈ Subgroup.normalizer (D.U : Set G) :=
      (Subgroup.normalizer (D.U : Set G)).inv_mem (hB d.property)
    have hm : (a : G)⁻¹ * g * (d : G)⁻¹ ∈ Subgroup.normalizer (D.U : Set G) :=
      (Subgroup.normalizer (D.U : Set G)).mul_mem
        ((Subgroup.normalizer (D.U : Set G)).mul_mem haN hg) hdN
    simpa only [hval, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_right, mul_inv_cancel, mul_one] using hm
  have hq := quotient_eq_one_of_normalizes_U C pin hproduct hBN n hn
  have hnB : (n : G) ∈ D.B :=
    (QuotientGroup.eq_one_iff (N := D.B.subgroupOf D.N) n).mp hq
  rw [hval]
  exact D.B.mul_mem (D.B.mul_mem a.property hnB) d.property

end Feit.CarterUnipotentNormalizerR16
