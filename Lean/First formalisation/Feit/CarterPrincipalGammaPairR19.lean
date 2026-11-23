import Feit.CarterActualWallWeylR17
import Feit.CarterOffGammaRawReverseR15

/-! A principal Gamma ray on an ambient simple-root line determines the
standard wall before any rank-one degree calculation. Its actual chosen
pair stabilizer therefore supplies standard-wall character invariance.
No pair-stability, degree, finite SL2 model or parameter hypothesis is used. -/
noncomputable section
open scoped Classical
namespace Feit.CarterPrincipalGammaPairR19
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterGammaCanonicalReflectionR17
open CarterRelativeActionR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  {d : ℕ} (rho : Representation ℂ (C.levi ∅) (Fin d → ℂ))
  (i : b.support) (q : X ⧸ C.rootSpan ∅)
  (hq : q ∈ relativeGamma C hgeo longest ∅ rho)
  (hspan : Submodule.span ℚ {q} = Submodule.span ℚ {relativeRoot C ∅ i.val})

include hBN hroot hgeo hq hspan

theorem chosenWeyl_eq_standardWall :
    chosenWeyl C hBN hroot hgeo longest ∅ rho q hq =
      standardWall C (standardLongest C longest) ∅ i.val := by
  have hK : insert i.val ∅ ⊆ b.support := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact i.property
    · exact (Finset.notMem_empty a ha).elim
  have hstable : C.imageSimple (wall C longest b ∅ i.val) ∅ = ∅ := by
    simp only [RootCoordinates.imageSimple, Finset.map_empty]
  have hsq := CarterStableWallSquareR15.square_eq_one
    C (standardLongest C longest) ∅ (Finset.empty_subset _) i.val i.property
    (Finset.notMem_empty _) hstable
  have hneg := CarterRelativeWallNegationR16.wall_relativeRoot_neg
    C longest b ∅ i.val hK (Finset.notMem_empty _) hstable hsq
  have hmem : q ∈ Submodule.span ℚ {relativeRoot C ∅ i.val} := by
    rw [← hspan]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  apply CarterActualWallWeylR17.chosenWeyl_eq_actual
    C hBN hroot hgeo longest ∅ (Finset.empty_subset _) rho q hq
    (wall C longest b ∅ i.val) hstable
  · rw [← hc, map_smul, hneg, smul_neg]
  · intro x
    rw [hspan]
    exact CarterRelativeWallDisplacementR16.wall_relativeEquiv_sub_mem_span
      C longest b ∅ i.val hK hstable x

theorem pair_stabilizes :
    pairStabilizes C ∅ rho (standardWall C (standardLongest C longest) ∅ i.val) := by
  have hp := chosen_pair C hBN hroot hgeo longest ∅ rho q hq
  rw [chosenWeyl_eq_standardWall C hBN hroot hgeo longest rho i q hq hspan] at hp
  exact hp

end Feit.CarterPrincipalGammaPairR19
