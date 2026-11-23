import Feit.CarterMovingLeviEquivR15
import Feit.CarterFieldRankOneTransportR14

/-! Actual local rank-one induction under the same Weyl representative.
The representation is transported on its original complex carrier. Index
identifications name the actual mapped subsets, without a covariance input. -/
noncomputable section
open scoped Classical
namespace Feit.CarterMovingRankOneR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterMovingParabolicR15 CarterMovingLeviEquivR15 CarterTransportedBaseR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  {d : ℕ}

def movedRho (w : D.W) (J J' : Finset I) (hJ : C.imageSimple w J = J')
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    Representation ℂ (C.levi J') (Fin d → ℂ) :=
  ρ.comp (leviEquiv C hBN hroot w J J' hJ).symm.toMonoidHom

theorem localInflated_character (w : D.W) (hgeo : LeviGeometry C)
    (base : P.Base) (J J' K K' : Finset I)
    (hJ : C.imageSimple w J = J') (hK : C.imageSimple w K = K')
    (hJK : J ⊆ K) (hKb : K ⊆ base.support)
    (hJK' : J' ⊆ K') (hKb' : K' ⊆ (movedBase C w base).support)
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) (x : localParabolic C base J K) :
    (movedRho C hBN hroot w J J' hJ ρ).character
      ((hgeo.local_split (movedBase C w base) J' K' hJK' hKb').projection
        (InductionTransport.subgroupEquiv (MulAut.conj (C.representative w)) _ _
          (localParabolic_mem_iff C hBN hroot w base J J' K K' hJ hK) x)) =
    ρ.character ((hgeo.local_split base J K hJK hKb).projection x) := by
  let h := hgeo.local_split base J K hJK hKb
  let h' := hgeo.local_split (movedBase C w base) J' K' hJK' hKb'
  letI : ((localRadical C base J K).subgroupOf (localParabolic C base J K)).Normal :=
    h.normal
  letI : ((localRadical C (movedBase C w base) J' K').subgroupOf
    (localParabolic C (movedBase C w base) J' K')).Normal := h'.normal
  exact InflatedInducedTransportR14.inflated_character (MulAut.conj (C.representative w))
    (localParabolic C base J K) (C.levi J) (localRadical C base J K)
    le_sup_left le_sup_right h.disjoint h.product
    (localParabolic C (movedBase C w base) J' K') (C.levi J')
    (localRadical C (movedBase C w base) J' K')
    le_sup_left le_sup_right h'.disjoint h'.product
    (localParabolic_mem_iff C hBN hroot w base J J' K K' hJ hK)
    (levi_mem_iff C hBN hroot w J J' hJ)
    (fun x hx => (localRadical_mem_iff C hBN hroot w base J J' K K' hJ hK x).mpr hx)
    ρ x

theorem rankOne_image (w : D.W) (J J' : Finset I)
    (hJ : C.imageSimple w J = J') (a : I) :
    C.imageSimple w (insert a J) = insert (C.act w a) J' := by
  rw [imageSimple_insert, hJ]

theorem rankOne_subset (w : D.W) (base : P.Base) (J J' : Finset I)
    (hJ : C.imageSimple w J = J') (a : I) (hK : insert a J ⊆ base.support) :
    insert (C.act w a) J' ⊆ (movedBase C w base).support := by
  rw [← rankOne_image C w J J' hJ a]
  exact imageSimple_subset C w base (insert a J) hK

def rankOneLeviEquiv (w : D.W) (J J' : Finset I)
    (hJ : C.imageSimple w J = J') (a : I) :
    C.levi (insert a J) ≃* C.levi (insert (C.act w a) J') :=
  leviEquiv C hBN hroot w _ _ (rankOne_image C w J J' hJ a)

theorem rankOneCharacter_moving (w : D.W) (hgeo : LeviGeometry C)
    (base : P.Base) (J J' : Finset I) (hJ : C.imageSimple w J = J')
    (a : I) (hK : insert a J ⊆ base.support)
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) (g : C.levi (insert a J)) :
    rankOneCharacter C hgeo (movedBase C w base) J' (C.act w a)
      (rankOne_subset C w base J J' hJ a hK) (movedRho C hBN hroot w J J' hJ ρ)
      (rankOneLeviEquiv C hBN hroot w J J' hJ a g) =
    rankOneCharacter C hgeo base J a hK ρ g := by
  let K := insert a J
  let K' := insert (C.act w a) J'
  let hk := rankOne_image C w J J' hJ a
  let hb' := rankOne_subset C w base J J' hJ a hK
  let A := (localParabolic C base J K).subgroupOf (C.levi K)
  let B := (localParabolic C (movedBase C w base) J' K').subgroupOf (C.levi K')
  let ψ : B → ℂ := fun x => (movedRho C hBN hroot w J J' hJ ρ).character
    ((hgeo.local_split (movedBase C w base) J' K' (Finset.subset_insert _ _) hb').projection
      (localInclusion C (movedBase C w base) J' K' x))
  have hψ : (fun x : A => ψ (localSubgroupEquiv C hBN hroot w base J J' K K' hJ hk x)) =
      fun x => ρ.character ((hgeo.local_split base J K (Finset.subset_insert a J) hK).projection
        (localInclusion C base J K x)) := by
    funext x
    dsimp only [ψ]
    rw [localSubgroup_inclusion]
    exact localInflated_character C hBN hroot w hgeo base J J' K K' hJ hk
      (Finset.subset_insert a J) hK (Finset.subset_insert _ _) hb' ρ
      (localInclusion C base J K x)
  have ht := InductionTransport.induced (leviEquiv C hBN hroot w K K' hk) A B
    (localSubgroup_mem_iff C hBN hroot w base J J' K K' hJ hk) ψ g
  change inducedCharacterFunction A
    (fun x => ψ (localSubgroupEquiv C hBN hroot w base J J' K K' hJ hk x)) g =
    inducedCharacterFunction B ψ (leviEquiv C hBN hroot w K K' hk g) at ht
  rw [hψ] at ht
  exact ht.symm

theorem rankOneCharacter_pullback (w : D.W) (hgeo : LeviGeometry C)
    (base : P.Base) (J J' : Finset I) (hJ : C.imageSimple w J = J')
    (a : I) (hK : insert a J ⊆ base.support)
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    rankOneCharacter C hgeo (movedBase C w base) J' (C.act w a)
      (rankOne_subset C w base J J' hJ a hK) (movedRho C hBN hroot w J J' hJ ρ) =
    fun g => rankOneCharacter C hgeo base J a hK ρ
      ((rankOneLeviEquiv C hBN hroot w J J' hJ a).symm g) := by
  funext g
  simpa only [MulEquiv.apply_symm_apply] using
    rankOneCharacter_moving C hBN hroot w hgeo base J J' hJ a hK ρ
      ((rankOneLeviEquiv C hBN hroot w J J' hJ a).symm g)

theorem unequalRankOneDegrees_moving_iff (w : D.W) (hgeo : LeviGeometry C)
    (base : P.Base) (J J' : Finset I) (hJ : C.imageSimple w J = J')
    (a : I) (hK : insert a J ⊆ base.support)
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    unequalRankOneDegrees C hgeo (movedBase C w base) J' (C.act w a)
      (rankOne_subset C w base J J' hJ a hK) (movedRho C hBN hroot w J J' hJ ρ) ↔
    unequalRankOneDegrees C hgeo base J a hK ρ := by
  rw [CarterSplitRootCarrierR14.unequalRankOneDegrees_iff,
    CarterSplitRootCarrierR14.unequalRankOneDegrees_iff, rankOneCharacter_pullback]
  exact InducedConstituentTransportR14.unequal_comp_equiv
    (rankOneLeviEquiv C hBN hroot w J J' hJ a).symm _

end Feit.CarterMovingRankOneR15
