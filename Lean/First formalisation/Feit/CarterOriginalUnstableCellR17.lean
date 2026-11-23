import Feit.CarterCharacterUnstableKernelR17
import Feit.CoinducedDoubleCosetDecompositionR16
import Feit.CarterMovingRootGroupsR15

/-! A genuine double-coset component vanishes when its original Weyl element
preserves the simple set but fails to stabilize the original cuspidal pair.
Normalizer membership and character instability are derived internally. -/
noncomputable section
namespace Feit.CarterOriginalUnstableCellR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterCoefficientIntertwinerR15 ParabolicLeviProjectionR13
open CoinducedDoubleCosetDecompositionR16 CarterCharacterUnstableKernelR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {d : ℕ} (J : Finset I) (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))
  (w : D.W) (hstable : C.imageSimple w J = J)
  (hnot : ¬ pairStabilizes C J ρ w)

include hstable hnot in
theorem inverse_character_unstable
    (hn : C.representative w ∈ Subgroup.normalizer (C.levi J : Set G)) :
    ¬ ∀ l : C.levi J,
      ρ.character (inverseLeviAction (C.levi J) (C.representative w) hn l) =
        ρ.character l := by
  intro hc
  apply hnot
  refine ⟨hstable, ?_⟩
  have hm (l : C.levi J) :
      (C.representative w)⁻¹ * (l : G) * C.representative w ∈ C.levi J := by
    rw [← inverseLeviAction_val (C.levi J) (C.representative w) hn l]
    exact (inverseLeviAction (C.levi J) (C.representative w) hn l).property
  refine ⟨hm, ?_⟩
  intro l
  have he : (⟨(C.representative w)⁻¹ * (l : G) * C.representative w, hm l⟩ : C.levi J) =
      inverseLeviAction (C.levi J) (C.representative w) hn l :=
    Subtype.ext (inverseLeviAction_val _ _ _ _).symm
  rw [he]
  exact hc l

variable {p : ℕ} (hBN : SplitBNAxioms C p)
  (hroot : RootTransporterCorrespondence C) (hgeo : StandardLeviSplits C)
  (hJ : J ⊆ b.support) [Representation.IsIrreducible ρ]

include hBN hroot hstable hnot in
theorem component_eq_zero_of_not_pair :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full J hJ).normal
    ∀ A : Representation.IntertwiningMap
      (Representation.coind (C.parabolic b J).subtype
        (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
          le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product ρ))
      (Representation.coind (C.parabolic b J).subtype
        (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
          le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product ρ)),
      component (C.parabolic b J)
        (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
          le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product ρ)
        (cellOf (C.parabolic b J) (C.representative w)) A = 0 := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  intro A
  have hn : C.representative w ∈ Subgroup.normalizer (C.levi J : Set G) := by
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    change C.conjugate (C.representative w) (C.levi J) = C.levi J
    rw [CarterMovingRootGroupsR15.levi_conjugate C hBN hroot, hstable]
  apply eq_zero_of_support_of_character_unstable (C.levi J) ρ
    (C.representative w) hn (C.parabolic b J) (C.radical b J)
    le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
    (inverse_character_unstable C J ρ w hstable hnot hn)
  intro v x hx
  exact component_support _ _ (C.representative w) A x v hx

end Feit.CarterOriginalUnstableCellR17
