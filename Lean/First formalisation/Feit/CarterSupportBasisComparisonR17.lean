import Feit.CarterOriginalSupportDimensionR16
import Feit.CoinducedSupportBasisR17
import Feit.CarterOriginalCellGeneratorR17

/-! Nonzero operators on an original stable support line differ by a scalar
unit. The identity cell is included, so the same actual support basis can be
used at the empty word as well as at the constructed simple generators. -/
noncomputable section
open scoped Classical
namespace Feit.CarterSupportBasisComparisonR17
open Representation CoinductionSupport CoinducedSupportEvaluationR16
open CoinducedDoubleCosetDecompositionR16 CoinducedSupportBasisR17
open CarterCoefficientSupportSpaceR16 CarterCoefficientSupportR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open ParabolicLeviProjectionR13

theorem exists_unit_smul_of_finrank_one {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] (S : Submodule K M)
    (hdim : Module.finrank K S = 1) (a b : M)
    (ha : a ∈ S) (hb : b ∈ S) (han : a ≠ 0) (hbn : b ≠ 0) :
    ∃ c : Kˣ, a = (c : K) • b := by
  have hb' : (⟨b, hb⟩ : S) ≠ 0 := fun h => hbn (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := _root_.exists_smul_eq_of_finrank_eq_one
    hdim hb' (⟨a, ha⟩ : S)
  have hv : c • b = a := congrArg Subtype.val hc
  have hcn : c ≠ 0 := by
    intro hz
    exact han (by simpa only [hz, zero_smul] using hv.symm)
  exact ⟨Units.mk0 c hcn, hv.symm⟩

theorem identity_mem_support {K G V : Type*} [Field K] [Group G] [Fintype G]
    [AddCommGroup V] [Module K V] (P : Subgroup G) (Z : Representation K P V) :
    (1 : End P Z) ∈ supportSpace P Z 1 := by
  intro v x hx
  have hxp : x ∉ P := by
    intro hp
    exact hx ⟨⟨x, hp⟩, 1, by simp⟩
  change (supportedUnit P Z v).val x = 0
  rw [supportedUnit_apply, dif_neg hxp]

theorem identity_ne_zero {K G V : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] [Nontrivial V]
    (P : Subgroup G) (Z : Representation K P V) : (1 : End P Z) ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  intro h
  have he := congrArg (fun A : End P Z => (A (supportedUnit P Z v)).val 1) h
  change (supportedUnit P Z v).val 1 = 0 at he
  exact hv ((supportedUnit_one P Z v).symm.trans he)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem pair_one (J : Finset I) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    pairStabilizes C J rho 1 := by
  refine ⟨by simp [RootCoordinates.imageSimple, RootCoordinates.act], ?_⟩
  have hn : C.representative 1 = (1 : G) := congrArg Subtype.val C.lift_one
  refine ⟨fun l => by simpa only [hn, inv_one, one_mul, mul_one] using l.property, ?_⟩
  intro l
  apply congrArg rho.character
  apply Subtype.ext
  simp only [hn, inv_one, one_mul, mul_one]

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C) (hgeo : StandardLeviSplits C)
  {F : Type*} [Field F] [Fintype F] (pin : SplitFieldPinning C F)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) [IsIrreducible rho]

include hBN hproduct hroot pin in
theorem compare_supported (w : D.W) (hp : pairStabilizes C J rho w) :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (hgeo.full J hJ).normal
    let Z := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product rho
    ∀ A B : End (C.parabolic b J) Z,
      A ∈ supportSpace (C.parabolic b J) Z (C.representative w) →
      B ∈ supportSpace (C.parabolic b J) Z (C.representative w) →
      A ≠ 0 → B ≠ 0 → ∃ c : ℂˣ, A = (c : ℂ) • B := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (hgeo.full J hJ).normal
  intro Z A B hA hB hnA hnB
  obtain ⟨M, _, _, hline⟩ :=
    CarterOriginalCellGeneratorR17.exists_cell_generator
      C hBN hproduct hroot hgeo pin J hJ rho w hp
  obtain ⟨a, ha⟩ := hline A (by
    intro x v hx
    exact hA v x (fun he => hx ((cell_eq_iff (C.parabolic b J) x
      (C.representative w)).mpr he)))
  obtain ⟨b, hb⟩ := hline B (by
    intro x v hx
    exact hB v x (fun he => hx ((cell_eq_iff (C.parabolic b J) x
      (C.representative w)).mpr he)))
  have ha0 : a ≠ 0 := by
    intro hz
    exact hnA (by simpa only [hz, zero_smul] using ha)
  have hb0 : b ≠ 0 := by
    intro hz
    exact hnB (by simpa only [hz, zero_smul] using hb)
  refine ⟨Units.mk0 (a / b) (div_ne_zero ha0 hb0), ?_⟩
  change A = (a / b) • B
  rw [ha, hb, smul_smul, div_mul_cancel₀ a hb0]

end Feit.CarterSupportBasisComparisonR17
