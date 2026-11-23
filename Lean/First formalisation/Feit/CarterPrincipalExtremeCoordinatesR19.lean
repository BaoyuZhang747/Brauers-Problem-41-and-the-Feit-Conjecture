import Feit.CarterCanonicalExtremeQuadraticR17

/-! An actual principal extreme Gamma ray determines a standard target
wall and a Gamma-sign-preserving Weyl transporter. These coordinates are
chosen before any finite rank-one model or coefficient normalization. -/
noncomputable section
open scoped Classical
namespace Feit.CarterPrincipalExtremeCoordinatesR19
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterOffGammaRawReverseR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem exists_target {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C) {d : ℕ}
    (rho : Representation ℂ (C.levi ∅) (Fin d → ℂ))
    (q : X ⧸ C.rootSpan ∅) (hq : q ∈ relativeGamma C hgeo longest ∅ rho)
    (hext : PositiveExtremeRayR17.ExtremePositiveRay
      (positiveRelativeGamma C hgeo longest ∅ rho) q) :
    ∃ w : D.W, ∃ i : b.support,
      w * chosenWeyl C hBN hroot hgeo longest ∅ rho q hq * w⁻¹ =
        standardWall C (standardLongest C longest) ∅ i.val ∧
      ∀ j ∈ Gamma C hgeo longest ∅ rho, b.IsPos (C.act w j) ↔ b.IsPos j := by
  obtain ⟨a, ha, hqa⟩ := hq
  subst q
  obtain ⟨beta, hbeta, hbetasign⟩ :=
    CarterExtremeAdaptedBaseR17.exists_adapted_base
      C hBN hroot hgeo longest ∅ (Finset.empty_subset _) rho a ha hext
  obtain ⟨w, _, _, hasimple, _, _, hsign⟩ :=
    CarterAdaptedBaseCoordinatesR17.exists_standard_coordinates
      C hgeo longest beta ∅ (Finset.empty_subset _) a
      (hbeta (Finset.mem_insert_self _ _)) (Finset.notMem_empty _) rho hbetasign
  have hw : C.imageSimple w ∅ = ∅ := by
    simp only [RootCoordinates.imageSimple, Finset.map_empty]
  have hstandard : insert (C.act w a) ∅ ⊆ b.support :=
    Finset.insert_subset_iff.mpr ⟨hasimple, Finset.empty_subset _⟩
  obtain ⟨haJ, base, hbase, hsquare, hpair, hunequal⟩ := ha
  have hchosen := CarterActualWallWeylR17.chosenWeyl_eq_wall
    C hBN hroot hgeo longest ∅ (Finset.empty_subset _) rho base a
    ⟨haJ, base, hbase, hsquare, hpair, hunequal⟩ hbase hpair.1 hsquare
  have hconj := CarterAssociatedRankOneR17.wall_standard_conjugate
    C longest base ∅ ∅ w hw a hbase hstandard
  refine ⟨w, ⟨C.act w a, hasimple⟩, ?_, hsign⟩
  rw [hchosen]
  exact hconj.symm

end Feit.CarterPrincipalExtremeCoordinatesR19
