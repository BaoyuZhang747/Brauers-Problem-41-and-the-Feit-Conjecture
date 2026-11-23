import Feit.CarterParabolicBruhatSeparationR17
import Feit.CarterOriginalCellVanishingR17

/-! The actual original pair stabilizer is in bijection with the retained
parabolic support cells. Injectivity uses proved parabolic Bruhat separation;
surjectivity uses the literal retained-cell definition. -/
noncomputable section
open scoped Classical
namespace Feit.CarterOriginalWeylCellsR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOriginalCellVanishingR17 CoinducedDoubleCosetDecompositionR16

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {d : ℕ} (J : Finset I) (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))

def cellMap (w : {w : D.W // pairStabilizes C J ρ w}) :
    ↥(Finset.univ.filter (retained C J ρ)) :=
  ⟨cellOf (C.parabolic b J) (C.representative w),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, w.property, rfl⟩⟩

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C) (hJ : J ⊆ b.support)

include hBN hproduct hroot hJ in
theorem cellMap_bijective : Function.Bijective (cellMap C J ρ) := by
  constructor
  · intro u v he
    apply Subtype.ext
    apply CarterParabolicBruhatSeparationR17.eq_of_cell_eq_of_stable
      C hBN hproduct hroot J hJ u v u.property.1 v.property.1
    exact congrArg Subtype.val he
  · intro c
    have hc : retained C J ρ (c : Cell (C.parabolic b J)) :=
      (Finset.mem_filter.mp c.property).2
    obtain ⟨w, hw, he⟩ := hc
    exact ⟨⟨w, hw⟩, Subtype.ext he⟩

def cellEquiv : {w : D.W // pairStabilizes C J ρ w} ≃
    ↥(Finset.univ.filter (retained C J ρ)) :=
  Equiv.ofBijective (cellMap C J ρ) (cellMap_bijective C J ρ hBN hproduct hroot hJ)

end Feit.CarterOriginalWeylCellsR17
