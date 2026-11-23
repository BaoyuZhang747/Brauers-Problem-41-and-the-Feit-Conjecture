import Feit.CarterCoefficientNormalizationR15
import Feit.CarterStableWallSquareR15
import Feit.CarterMovingRootGroupsR15

/-! The actual stable relative wall has a coefficient unit on the original
Levi representation with its genuine representative-square relation.
Normalizer membership and square-in-Levi are derived from the original root
geometry. Nonvanishing and Hecke normalization of the average remain separate. -/
noncomputable section
namespace Feit.CarterStableWallCoefficientR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeWallSignR15 CarterCoefficientIntertwinerR15

variable {G I X Y V : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  [AddCommGroup V] [Module ℂ V]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (longest : StandardLongestChoices C) (J : Finset I) (a : I)
  (hstable : C.imageSimple (standardWall C longest J a) J = J)

include hBN hroot hstable in
theorem representative_mem_normalizer :
    C.representative (standardWall C longest J a) ∈
      Subgroup.normalizer (C.levi J : Set G) := by
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  change C.conjugate (C.representative (standardWall C longest J a)) (C.levi J) = _
  rw [CarterMovingRootGroupsR15.levi_conjugate C hBN hroot, hstable]

theorem exists_normalized_wall_unit (hJ : J ⊆ b.support)
    (ha : a ∈ b.support) (haJ : a ∉ J)
    (ρ : Representation ℂ (C.levi J) V) [Representation.IsIrreducible ρ]
    (hchar : ∀ l : C.levi J,
      ρ.character (inverseLeviAction (C.levi J)
        (C.representative (standardWall C longest J a))
        (representative_mem_normalizer C hBN hroot longest J a hstable) l) =
          ρ.character l) :
    ∃ S : (Module.End ℂ V)ˣ,
      (∀ (l : C.levi J) (v : V),
        (S : Module.End ℂ V) (ρ (inverseLeviAction (C.levi J)
          (C.representative (standardWall C longest J a))
          (representative_mem_normalizer C hBN hroot longest J a hstable) l) v) =
            ρ l ((S : Module.End ℂ V) v)) ∧
      S ^ 2 = ρ.asGroupHom
        ⟨C.representative (standardWall C longest J a) ^ 2,
          (CarterStableWallSquareR15.representative_square_mem
            C longest J hJ a ha haJ hstable).2⟩ := by
  exact CarterCoefficientNormalizationR15.exists_normalized_unit_power
    (C.levi J) (C.representative (standardWall C longest J a))
    (representative_mem_normalizer C hBN hroot longest J a hstable) ρ hchar 2
    (CarterStableWallSquareR15.representative_square_mem
      C longest J hJ a ha haJ hstable).2

end Feit.CarterStableWallCoefficientR15
