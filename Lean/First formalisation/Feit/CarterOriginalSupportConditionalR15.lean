import Feit.CarterSupportProjectionR15
import Feit.CarterPositiveLeviUR15
import Feit.CarterPairCoefficientR15
import Feit.CarterCoefficientSupportR15

/-! The original coefficient operator is nonzero under an explicit unresolved
structural condition on the SAME Levi. No overlap or normalized coefficient
is supplied: the overlap is derived, and the same normalized unit is constructed.
This is not an inhabitant of the original Levi structural condition. -/

noncomputable section

namespace Feit.CarterOriginalSupportConditionalR15

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterPositiveLeviUR15 CarterCoefficientIntertwinerR15
open CarterCoefficientSupportR15 CarterPairCoefficientR15
open ParabolicLeviProjectionR13 CoinductionSupport

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C) (hgeo : StandardLeviSplits C)

include hBN hproduct in
theorem radical_isPGroup (J : Finset I) : IsPGroup p (C.radical b J) := by
  apply hBN.U_pgroup.to_le
  rw [← positiveLeviU_sup_radical C hBN hproduct J]
  exact le_sup_right

include hBN hproduct hroot hgeo in
theorem stable_overlap (J : Finset I) (hJ : J ⊆ b.support)
    (w : D.W) (hstable : C.imageSimple w J = J)
    (hcore : ∀ H : Subgroup (C.levi J), H.Normal → IsPGroup p H → H = ⊥) :
    (C.radical b J).map (MulAut.conj (C.representative w)⁻¹).toMonoidHom ⊓
      C.parabolic b J ≤ C.radical b J := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  have hn : C.representative w ∈ Subgroup.normalizer (C.levi J : Set G) := by
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    change C.conjugate (C.representative w) (C.levi J) = _
    rw [CarterMovingRootGroupsR15.levi_conjugate C hBN hroot, hstable]
  exact CarterSupportProjectionR15.inverse_conjugate_intersection_le_radical
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (hgeo.full J hJ).disjoint (hgeo.full J hJ).product p
    (radical_isPGroup C hBN hproduct J) (C.representative w) hn hcore

variable {d : ℕ} (J : Finset I) (hJ : J ⊆ b.support)
  (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) [Representation.IsIrreducible ρ]
  (w : D.W) (hpair : pairStabilizes C J ρ w)

include hproduct in
theorem exists_normalized_nonzero_coefficient
    (hcore : ∀ H : Subgroup (C.levi J), H.Normal → IsPGroup p H → H = ⊥)
    (m : ℕ) (hw : w ^ m = 1) :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full J hJ).normal
    ∃ S : (Module.End ℂ (Fin d → ℂ))ˣ,
      ∃ hS : ∀ (l : C.levi J) (v : Fin d → ℂ),
        (S : Module.End ℂ (Fin d → ℂ))
          (ρ (inverseLeviAction (C.levi J) (C.representative w)
            (representative_mem_normalizer C hBN hroot J ρ w hpair) l) v) =
          ρ l ((S : Module.End ℂ (Fin d → ℂ)) v),
      S ^ m = ρ.asGroupHom
        ⟨C.representative w ^ m, CarterRepresentativeDefectR15.power_mem_levi C J w m hw⟩ ∧
      coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
        le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
        ρ (C.representative w) (representative_mem_normalizer C hBN hroot J ρ w hpair)
        (S : Module.End ℂ (Fin d → ℂ)) hS ≠ 0 ∧
      ∀ v : Fin d → ℂ,
        (coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
          le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
          ρ (C.representative w) (representative_mem_normalizer C hBN hroot J ρ w hpair)
          (S : Module.End ℂ (Fin d → ℂ)) hS
          (supportedUnit (C.parabolic b J)
            (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
              le_sup_left le_sup_right (hgeo.full J hJ).disjoint
              (hgeo.full J hJ).product ρ) v)).val (C.representative w) =
          ((Nat.card (C.radical b J) : ℂ)⁻¹ *
            ((overlap (C.parabolic b J) (C.radical b J) (C.representative w)).card : ℂ)) •
              (S : Module.End ℂ (Fin d → ℂ)) v := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  letI : Nontrivial ρ.asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (C.levi J)) ρ.asModule
  letI : Nontrivial (Fin d → ℂ) := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨S, hS, hpow⟩ := exists_normalized_unit C hBN hroot J ρ w hpair m hw
  have hinter := stable_overlap C hBN hproduct hroot hgeo J hJ w hpair.1 hcore
  refine ⟨S, hS, hpow, ?_, ?_⟩
  · exact coefficientThetaMap_ne_zero (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
      ρ (C.representative w) (representative_mem_normalizer C hBN hroot J ρ w hpair)
      S hS hinter
  · intro v
    exact coefficientThetaMap_supportedUnit (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
      ρ (C.representative w) (representative_mem_normalizer C hBN hroot J ρ w hpair)
      (S : Module.End ℂ (Fin d → ℂ)) hS hinter v

end Feit.CarterOriginalSupportConditionalR15
