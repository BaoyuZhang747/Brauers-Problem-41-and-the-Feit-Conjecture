import Feit.CarterLocalCoefficientR16
import Feit.CarterAdmissibleOverlapR16
import Feit.CarterAdmissibleOutsideParabolicR16

/-! The original coefficient unit acts by the literal local radical average
on the actual larger-Levi induced carrier at the explicit admissible base. Covariance, nonzero value and
zero trace are derived from the same original data. -/
noncomputable section
open scoped Classical
namespace Feit.CarterAdmissibleLocalCoefficientR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 ParabolicLeviProjectionR13
open ParabolicSubgroupRestrictionR16 CarterCoefficientIntertwinerR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : LeviGeometry C) (base : P.Base) (J : Finset I) (a : I)
  (hK : insert a J ⊆ base.support) {d : ℕ}
  (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))

local instance subgroupFintype (H : Subgroup G) : Fintype H := Fintype.ofFinite _

local notation "H0" => C.levi (insert a J)
local notation "L0" => C.levi J
local notation "U0" => localRadical C base J (insert a J)
local notation "P0" => localParabolic C base J (insert a J)
local notation "split0" => hgeo.local_split base J (insert a J) (Finset.subset_insert a J) hK
local notation "le0" => hgeo.local_le base J (insert a J) (Finset.subset_insert a J) hK

def coefficient : Representation ℂ ((L0).subgroupOf H0) (Fin d → ℂ) :=
  ρ.comp (Subgroup.subgroupOfEquivOfLe
    ((show L0 ≤ P0 from le_sup_left).trans le0)).toMonoidHom

include hgeo hK in
theorem normal : (((U0).subgroupOf H0).subgroupOf ((P0).subgroupOf H0)).Normal := by
  letI : ((U0).subgroupOf P0).Normal := (split0).normal
  exact restricted_normal P0 U0 H0 le_sup_right

def inflated : Representation ℂ ((P0).subgroupOf H0) (Fin d → ℂ) := by
  letI : (((U0).subgroupOf H0).subgroupOf ((P0).subgroupOf H0)).Normal := normal C hgeo base J a hK
  exact inflate ((P0).subgroupOf H0) ((L0).subgroupOf H0) ((U0).subgroupOf H0)
    (Subgroup.subgroupOf_mono H0 le_sup_left) (Subgroup.subgroupOf_mono H0 le_sup_right)
    (restricted_disjoint L0 U0 H0 (split0).disjoint)
    (restricted_factor P0 L0 U0 H0 le_sup_left le_sup_right (split0).product le0)
    (coefficient C hgeo base J a hK ρ)

def representation := Representation.coind ((P0).subgroupOf H0).subtype (inflated C hgeo base J a hK ρ)

theorem inflated_eq : inflated C hgeo base J a hK ρ =
    ρ.comp ((hgeo.local_split base J (insert a J) (Finset.subset_insert a J) hK).projection.comp
    (localInclusion C base J (insert a J))) := by
  letI : ((U0).subgroupOf P0).Normal := (split0).normal
  apply MonoidHom.ext
  intro x
  exact inflate_compat P0 L0 U0 H0 le_sup_left le_sup_right
    (split0).disjoint (split0).product le0 ρ x

theorem character : (representation C hgeo base J a hK ρ).character =
    rankOneCharacter C hgeo base J a hK ρ := by
  change (Representation.coind ((P0).subgroupOf H0).subtype (inflated C hgeo base J a hK ρ)).character = _
  rw [inflated_eq]
  exact coind_character_eq_inducedCharacterFunction _ _

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (w : D.W) (hpair : pairStabilizes C J ρ w)
  (hnH : C.representative w ∈ C.levi (insert a J))

include hBN hroot hpair in
theorem normalizer : (⟨C.representative w, hnH⟩ : H0) ∈
    Subgroup.normalizer (((L0).subgroupOf H0) : Set H0) := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  exact (Subgroup.mem_normalizer_iff.mp
    (CarterPairCoefficientR15.representative_mem_normalizer C hBN hroot J ρ w hpair)) (x : G)

variable (S : (Module.End ℂ (Fin d → ℂ))ˣ)
  (hS : ∀ (l : C.levi J) (v : Fin d → ℂ), (S : Module.End ℂ (Fin d → ℂ))
    (ρ (inverseLeviAction (C.levi J) (C.representative w)
      (CarterPairCoefficientR15.representative_mem_normalizer C hBN hroot J ρ w hpair) l) v) =
      ρ l ((S : Module.End ℂ (Fin d → ℂ)) v))

include hS in
theorem covariance (l : (L0).subgroupOf H0) (v : Fin d → ℂ) :
    (S : Module.End ℂ (Fin d → ℂ))
      (coefficient C hgeo base J a hK ρ (inverseLeviAction ((L0).subgroupOf H0)
        (⟨C.representative w, hnH⟩ : H0) (normalizer C J a ρ hBN hroot w hpair hnH) l) v) =
      coefficient C hgeo base J a hK ρ l ((S : Module.End ℂ (Fin d → ℂ)) v) := by
  exact SubgroupCoefficientCovarianceR16.covariance L0 H0
    ((show L0 ≤ P0 from le_sup_left).trans le0) (⟨C.representative w, hnH⟩ : H0)
    (CarterPairCoefficientR15.representative_mem_normalizer C hBN hroot J ρ w hpair)
    (normalizer C J a ρ hBN hroot w hpair hnH) ρ (S : Module.End ℂ (Fin d → ℂ)) hS l v

def operator : Representation.IntertwiningMap (representation C hgeo base J a hK ρ)
    (representation C hgeo base J a hK ρ) := by
  letI : (((U0).subgroupOf H0).subgroupOf ((P0).subgroupOf H0)).Normal := normal C hgeo base J a hK
  exact coefficientThetaMap ((P0).subgroupOf H0) ((L0).subgroupOf H0) ((U0).subgroupOf H0)
    (Subgroup.subgroupOf_mono H0 le_sup_left) (Subgroup.subgroupOf_mono H0 le_sup_right)
    (restricted_disjoint L0 U0 H0 (split0).disjoint)
    (restricted_factor P0 L0 U0 H0 le_sup_left le_sup_right (split0).product le0)
    (coefficient C hgeo base J a hK ρ) (⟨C.representative w, hnH⟩ : H0)
    (normalizer C J a ρ hBN hroot w hpair hnH) (S : Module.End ℂ (Fin d → ℂ))
    (covariance C hgeo base J a hK ρ hBN hroot w hpair hnH S hS)

theorem operator_apply (f : Representation.coindV ((P0).subgroupOf H0).subtype
    (inflated C hgeo base J a hK ρ)) (x : H0) :
    (operator C hgeo base J a hK ρ hBN hroot w hpair hnH S hS f).val x =
      (S : Module.End ℂ (Fin d → ℂ))
        (RadicalAverageTranslationR14.theta (K := ℂ) ((U0).subgroupOf H0)
          (⟨C.representative w, hnH⟩ : H0) f.val x) := rfl

variable (hproduct : ReducedWordProduct C) {k : Type*} [Field k] [Fintype k]
  (pin : SplitFieldPinning C k) (hJ : J ⊆ b.support)

include hproduct pin hJ in
theorem operator_ne_zero [Representation.IsIrreducible ρ] :
    operator C hgeo base J a hK ρ hBN hroot w hpair hnH S hS ≠ 0 := by
  letI : Nontrivial ρ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ L0) ρ.asModule
  letI : Nontrivial (Fin d → ℂ) := ρ.asModuleEquiv.symm.nontrivial
  letI : (((U0).subgroupOf H0).subgroupOf ((P0).subgroupOf H0)).Normal := normal C hgeo base J a hK
  exact CarterCoefficientSupportR15.coefficientThetaMap_ne_zero
    ((P0).subgroupOf H0) ((L0).subgroupOf H0) ((U0).subgroupOf H0)
    (Subgroup.subgroupOf_mono H0 le_sup_left) (Subgroup.subgroupOf_mono H0 le_sup_right)
    (restricted_disjoint L0 U0 H0 (split0).disjoint)
    (restricted_factor P0 L0 U0 H0 le_sup_left le_sup_right (split0).product le0)
    (coefficient C hgeo base J a hK ρ) (⟨C.representative w, hnH⟩ : H0)
    (normalizer C J a ρ hBN hroot w hpair hnH) S
    (covariance C hgeo base J a hK ρ hBN hroot w hpair hnH S hS)
    (CarterAdmissibleOverlapR16.local_overlap C hBN hproduct hroot hgeo pin
      base J (insert a J) hJ ((Finset.subset_insert a J).trans hK) w hpair.1 hnH)

include hproduct pin hJ in
theorem operator_trace (hw : w ≠ 1) :
    LinearMap.trace ℂ (Representation.coindV ((P0).subgroupOf H0).subtype
      (inflated C hgeo base J a hK ρ))
      (operator C hgeo base J a hK ρ hBN hroot w hpair hnH S hS).toLinearMap = 0 := by
  letI : (((U0).subgroupOf H0).subgroupOf ((P0).subgroupOf H0)).Normal := normal C hgeo base J a hK
  have hout : (⟨C.representative w, hnH⟩ : H0) ∉ (P0).subgroupOf H0 := by
    intro hm
    have hle : P0 ≤ C.parabolic base J :=
      sup_le le_sup_left (inf_le_left.trans le_sup_right)
    exact hw (CarterAdmissibleOutsideParabolicR16.eq_one_of_stable_lift_mem
      C hBN hproduct hroot (standardGeometry C hgeo) pin base J
      ((Finset.subset_insert a J).trans hK) w hpair.1 (hle hm))
  exact CarterCoefficientTraceZeroR16.trace_coefficientThetaMap
    ((P0).subgroupOf H0) ((L0).subgroupOf H0) ((U0).subgroupOf H0)
    (Subgroup.subgroupOf_mono H0 le_sup_left) (Subgroup.subgroupOf_mono H0 le_sup_right)
    (restricted_disjoint L0 U0 H0 (split0).disjoint)
    (restricted_factor P0 L0 U0 H0 le_sup_left le_sup_right (split0).product le0)
    (coefficient C hgeo base J a hK ρ) (⟨C.representative w, hnH⟩ : H0)
    (normalizer C J a ρ hBN hroot w hpair hnH) (S : Module.End ℂ (Fin d → ℂ))
    (covariance C hgeo base J a hK ρ hBN hroot w hpair hnH S hS) hout

end Feit.CarterAdmissibleLocalCoefficientR16
