import Feit.CarterParabolicCellRegionR17
import Feit.CarterDistinguishedGroupCellsR17

/-! The original rank-one parabolic consists of precisely its two original
Borel double cosets. This derives coverage from the already constructed
parabolic action and separation from the original normalizer quotient.
The local index and character extension are not assumed or concluded here. -/
noncomputable section
namespace Feit.CarterRankOneBruhatCellsR19
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterParabolicCellRegionR17 CoinducedDoubleCosetDecompositionR16

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C)

include hBN hproduct hroot in
theorem two_cells (i : b.support) (g : C.parabolic b {i.val}) :
    (g : G) ∈ D.B ∨ (g : G) ∈ C.doubleCoset (C.representative (C.coxeter.simple i)) := by
  have hJ : ({i.val} : Finset I) ⊆ b.support := by
    intro a ha
    simpa only [Finset.mem_singleton.mp ha] using i.property
  have hstable : ∀ j : b.support, (j : I) ∈ ({i.val} : Finset I) →
      ∀ w : D.W, (w = 1 ∨ w = C.coxeter.simple i) →
        (C.coxeter.simple j * w = 1 ∨
          C.coxeter.simple j * w = C.coxeter.simple i) := by
    intro j hj w hw
    have hji : j = i := Subtype.ext (Finset.mem_singleton.mp hj)
    subst j
    rcases hw with rfl | rfl
    · exact Or.inr (mul_one _)
    · exact Or.inl (C.coxeter.simple_mul_simple_self i)
  have hone : region C (fun w => w = 1 ∨ w = C.coxeter.simple i) (1 : G) := by
    refine ⟨1, Or.inl rfl, ?_⟩
    simp only [RootCoordinates.representative, C.lift_one, Subgroup.coe_one]
  have h := parabolic_mul_region C hBN hproduct hroot {i.val} hJ
    (fun w => w = 1 ∨ w = C.coxeter.simple i) hstable g 1 hone
  simp only [mul_one] at h
  obtain ⟨w, hw, he⟩ := h
  rcases hw with rfl | rfl
  · left
    obtain ⟨a, d, hd⟩ := (cell_eq_iff D.B _ _).mp he
    simp only [RootCoordinates.representative, C.lift_one,
      Subgroup.coe_one, mul_one] at hd
    rw [hd]
    exact D.B.mul_mem a.property d.property
  · right
    exact (cell_eq_iff D.B _ _).mp he

include hBN in
theorem disjoint_cells (i : b.support) :
    Disjoint (D.B : Set G) (C.doubleCoset (C.representative (C.coxeter.simple i))) := by
  apply Set.disjoint_left.mpr
  intro g hg hs
  have hb : cellOf D.B g = cellOf D.B (C.representative (1 : D.W)) := by
    apply (cell_eq_iff D.B _ _).mpr
    refine ⟨⟨g, hg⟩, 1, ?_⟩
    simp only [RootCoordinates.representative, C.lift_one, Subgroup.coe_one, mul_one]
  have hc := (cell_eq_iff D.B g (C.representative (C.coxeter.simple i))).mpr hs
  have he := CarterBruhatSeparationR17.representative_cell_injective C hBN
    (hb.symm.trans hc)
  have hl := congrArg C.coxeter.length he
  have h01 : (0 : ℕ) = 1 := by
    simpa only [C.coxeter.length_one, C.coxeter.length_simple] using hl
  exact Nat.zero_ne_one h01

variable {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hgeo : StandardLeviSplits C)

include hBN hproduct hroot pin hgeo in
theorem mem_parabolic_iff (i : b.support) (g : G) :
    g ∈ C.parabolic b {i.val} ↔
      g ∈ D.B ∨ g ∈ C.doubleCoset (C.representative (C.coxeter.simple i)) := by
  constructor
  · intro hg
    exact two_cells C hBN hproduct hroot i ⟨g, hg⟩
  · intro hg
    have hB := CarterDistinguishedGroupCellsR17.B_le_parabolic C hBN hproduct {i.val}
    rcases hg with hg | ⟨a, d, rfl⟩
    · exact hB hg
    · have hJ : ({i.val} : Finset I) ⊆ b.support := by
        intro a ha
        simpa only [Finset.mem_singleton.mp ha] using i.property
      have hs := CarterSimpleLiftLeviR16.simple_representative_mem_levi
        C hBN hroot pin hproduct hgeo {i.val} hJ i.val (Finset.mem_singleton_self _)
      have he : C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P i.val) =
          C.coxeter.simple i := by
        apply C.rootWeyl.injective
        rw [MulEquiv.apply_symm_apply, C.simple_compat]
      rw [he] at hs
      exact (C.parabolic b {i.val}).mul_mem
        ((C.parabolic b {i.val}).mul_mem (hB a.property)
          ((show C.levi {i.val} ≤ C.parabolic b {i.val} from le_sup_left) hs))
        (hB d.property)

end Feit.CarterRankOneBruhatCellsR19
