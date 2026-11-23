import Feit.CarterParabolicCellRegionR17
import Feit.CarterStableWeylCellUniquenessR17

/-! Equality of original parabolic group cells forces the corresponding
Weyl double-coset relation. Stable Weyl labels are therefore unique in those
actual cells; no parabolic Bruhat decomposition is supplied as an input. -/
noncomputable section
namespace Feit.CarterParabolicBruhatSeparationR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14 CarterLongestConjugationR15
open CarterParabolicCellRegionR17 CarterDistinguishedDoubleCosetR17
open CoinducedDoubleCosetDecompositionR16 RootCoxeterLengthR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C)

include hBN hproduct hroot in
theorem inDoubleCoset_of_representative_eq (J K : Finset I)
    (hJ : J ⊆ b.support) (hK : K ⊆ b.support) (w v : D.W)
    (a : C.parabolic b J) (d : C.parabolic b K)
    (he : C.representative v = (a : G) * C.representative w * (d : G)) :
    inDoubleCoset C J K w v := by
  have hs (L : Finset I) (i : b.support) (hi : (i : I) ∈ L) :
      C.coxeter.simple i ∈ subsystem C L := by
    rw [← rootReflection_simple P b C.coxeter C.rootWeyl C.simple_compat i]
    exact reflection_mem C L i hi
  have hleft : ∀ i : b.support, (i : I) ∈ J → ∀ x,
      inDoubleCoset C J K w x → inDoubleCoset C J K w (C.coxeter.simple i * x) := by
    intro i hi x hx
    exact mul_left_mem C J K w x _ (hs J i hi) hx
  have hright : ∀ i : b.support, (i : I) ∈ K → ∀ x,
      inDoubleCoset C J K w x → inDoubleCoset C J K w (x * C.coxeter.simple i) := by
    intro i hi x hx
    exact mul_right_mem C J K w x _ (hs K i hi) hx
  have hself : region C (inDoubleCoset C J K w) (C.representative w) :=
    ⟨w, self_mem C J K w, rfl⟩
  have hl := parabolic_mul_region C hBN hproduct hroot J hJ
    (inDoubleCoset C J K w) hleft a (C.representative w) hself
  have hr := region_mul_parabolic C hBN hproduct hroot K hK
    (inDoubleCoset C J K w) hright _ d hl
  rw [← he] at hr
  obtain ⟨x, hx, hcell⟩ := hr
  have hv : v = x := CarterBruhatSeparationR17.representative_cell_injective C hBN hcell
  simpa only [hv] using hx

include hBN hproduct hroot in
theorem inDoubleCoset_of_cell_eq (J : Finset I) (hJ : J ⊆ b.support) (u v : D.W)
    (he : cellOf (C.parabolic b J) (C.representative v) =
      cellOf (C.parabolic b J) (C.representative u)) :
    inDoubleCoset C J J u v := by
  obtain ⟨a, d, h⟩ := (cell_eq_iff (C.parabolic b J) _ _).mp he
  exact inDoubleCoset_of_representative_eq C hBN hproduct hroot J J hJ hJ u v a d h

include hBN hproduct hroot in
theorem eq_of_cell_eq_of_stable (J : Finset I) (hJ : J ⊆ b.support) (u v : D.W)
    (hu : C.imageSimple u J = J) (hv : C.imageSimple v J = J)
    (he : cellOf (C.parabolic b J) (C.representative u) =
      cellOf (C.parabolic b J) (C.representative v)) : u = v := by
  exact CarterStableWeylCellUniquenessR17.eq_of_same_doubleCoset_of_stable
    C J hJ v u hv hu (inDoubleCoset_of_cell_eq C hBN hproduct hroot J hJ v u he)

end Feit.CarterParabolicBruhatSeparationR17
