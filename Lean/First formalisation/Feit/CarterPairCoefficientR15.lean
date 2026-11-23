import Feit.CarterCoefficientNormalizationR15
import Feit.CarterMovingRootGroupsR15
import Feit.CarterRepresentativeDefectR15

/-! Normalize the coefficient map from the SAME original Carter pair.
The existing pair-stabilizer condition supplies character invariance, and
the actual Weyl power gives the literal representative power in the Levi.
No comparison of independently chosen longest elements is used. -/
noncomputable section
namespace Feit.CarterPairCoefficientR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterCoefficientIntertwinerR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  {d : ℕ} (J : Finset I) (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))
  (w : D.W)

include hBN hroot in
theorem representative_mem_normalizer (hpair : pairStabilizes C J ρ w) :
    C.representative w ∈ Subgroup.normalizer (C.levi J : Set G) := by
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  change C.conjugate (C.representative w) (C.levi J) = _
  rw [CarterMovingRootGroupsR15.levi_conjugate C hBN hroot, hpair.1]

theorem character_fixed (hpair : pairStabilizes C J ρ w) :
    ∀ l : C.levi J, ρ.character (inverseLeviAction (C.levi J) (C.representative w)
      (representative_mem_normalizer C hBN hroot J ρ w hpair) l) = ρ.character l := by
  obtain ⟨h, hc⟩ := hpair.2
  intro l
  have he : inverseLeviAction (C.levi J) (C.representative w)
      (representative_mem_normalizer C hBN hroot J ρ w hpair) l =
        ⟨(C.representative w)⁻¹ * (l : G) * C.representative w, h l⟩ := by
    apply Subtype.ext
    exact inverseLeviAction_val _ _ _ _
  rw [he]
  exact hc l

theorem exists_normalized_unit [Representation.IsIrreducible ρ]
    (hpair : pairStabilizes C J ρ w) (m : ℕ) (hw : w ^ m = 1) :
    ∃ S : (Module.End ℂ (Fin d → ℂ))ˣ,
      (∀ (l : C.levi J) (v : Fin d → ℂ),
        (S : Module.End ℂ (Fin d → ℂ))
          (ρ (inverseLeviAction (C.levi J) (C.representative w)
            (representative_mem_normalizer C hBN hroot J ρ w hpair) l) v) =
          ρ l ((S : Module.End ℂ (Fin d → ℂ)) v)) ∧
      S ^ m = ρ.asGroupHom
        ⟨C.representative w ^ m, CarterRepresentativeDefectR15.power_mem_levi C J w m hw⟩ := by
  exact CarterCoefficientNormalizationR15.exists_normalized_unit_power
    (C.levi J) (C.representative w)
    (representative_mem_normalizer C hBN hroot J ρ w hpair) ρ
    (character_fixed C hBN hroot J ρ w hpair) m
    (CarterRepresentativeDefectR15.power_mem_levi C J w m hw)

end Feit.CarterPairCoefficientR15
