import Feit.E8A4OriginalCenterEvaluationR50
import Feit.E8A4OriginalNormalizerQuotientR50
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! The same original lattice quotient and evaluation pairing yield the
centre order and a faithful action of the actual geometric normalizer
quotient. Only primitive torus evaluation/root kernel and its covariance
are supplied, not centre order or action faithfulness. -/
noncomputable section
namespace Feit.E8A4OriginalCenterActionR50
open TypeA4PairGlueLatticeR20 TypeA4PairQuotientQuarterTurnR20
open E8A4OriginalNormalizerQuotientR50

variable {G A Q T0 Z F : Type*} [Group G] [CommGroup A] [CommGroup Q]
  [Group T0] [Group Z] [Field F] [IsSepClosed F] [NeZero (5 : F)]
  (X T : Subgroup G)
  (S : E8A4OriginalNormalizerActionR50.Source (intersectionKernel X T))
  (C : E8A4OriginalCenterEvaluationR50.Source (A := A) (Q := Q)
    (T := T0) (Z := Z) (F := F))
  (e : Q ≃ GlueQuotient)

include e in
theorem original_lattice_quotient_card : Nat.card Q = 5 :=
  (Nat.card_congr e).trans glue_quotient_card

include C e in
theorem original_center_order : Nat.card Z = 5 := by
  letI : Finite Q := Finite.of_equiv (ZMod 5) (e.trans coordinate.toEquiv).symm
  have hd : Monoid.exponent Q ∣ 5 := by
    rw [← original_lattice_quotient_card e]
    exact Group.exponent_dvd_nat_card
  letI : HasEnoughRootsOfUnity F (Monoid.exponent Q) :=
    HasEnoughRootsOfUnity.of_dvd F hd
  exact C.original_center_card.trans (original_lattice_quotient_card e)

def originalWeights : intersection X T →* Equiv.Perm Q :=
  e.symm.permCongrHom.toMonoidHom.comp S.quotientAction

theorem original_weights_kernel : (originalWeights X T S e).ker = intersectionKernel X T := by
  exact (MonoidHom.ker_comp_of_injective S.quotientAction e.symm.permCongrHom.toMonoidHom
    e.symm.permCongrHom.injective).trans S.original_kernel

variable (points : intersection X T →* Equiv.Perm Z)
  (hpair : ∀ h z q, C.centerEvaluation (points h z) (originalWeights X T S e h q) =
    C.centerEvaluation z q)

include hpair in
theorem original_points_kernel : points.ker = intersectionKernel X T := by
  letI : Finite Q := Finite.of_equiv (ZMod 5) (e.trans coordinate.toEquiv).symm
  have hd : Monoid.exponent Q ∣ 5 := by
    rw [← original_lattice_quotient_card e]
    exact Group.exponent_dvd_nat_card
  letI : HasEnoughRootsOfUnity F (Monoid.exponent Q) :=
    HasEnoughRootsOfUnity.of_dvd F hd
  exact (C.original_action_kernel points (originalWeights X T S e) hpair).trans
    (original_weights_kernel X T S e)

def originalIntersectionCenterAction : intersection X T ⧸ intersectionKernel X T →* Equiv.Perm Z :=
  QuotientGroup.lift (intersectionKernel X T) points
    (original_points_kernel X T S C e points hpair).ge

theorem original_intersection_center_action_injective :
    Function.Injective (originalIntersectionCenterAction X T S C e points hpair) := by
  exact (QuotientGroup.injective_lift_iff (intersectionKernel X T) points
    (original_points_kernel X T S C e points hpair).ge).mpr
      (original_points_kernel X T S C e points hpair).symm

variable (hadjust : ∀ n : G, n ∈ Subgroup.normalizer (X : Set G) →
  ∃ x ∈ X, x * n ∈ Subgroup.normalizer (T : Set G))

def originalNormalizerCenterAction :
    (Subgroup.normalizer (X : Set G)) ⧸ normalizerKernel X →* Equiv.Perm Z :=
  (originalIntersectionCenterAction X T S C e points hpair).comp
    (originalGeometricQuotientEquiv X T hadjust).symm.toMonoidHom

theorem original_normalizer_center_action_injective :
    Function.Injective (originalNormalizerCenterAction X T S C e points hpair hadjust) :=
  (original_intersection_center_action_injective X T S C e points hpair).comp
    (originalGeometricQuotientEquiv X T hadjust).symm.injective

/-- This fixes the action on every original torus-normalizing representative;
the same geometric quotient map is surjective. -/
theorem original_normalizer_center_action_value (h : intersection X T) :
    originalNormalizerCenterAction X T S C e points hpair hadjust
      (originalProjection X T h) = points h := by
  have he : originalGeometricQuotientEquiv X T hadjust
      (QuotientGroup.mk' (intersectionKernel X T) h) = originalProjection X T h := rfl
  change originalIntersectionCenterAction X T S C e points hpair
    ((originalGeometricQuotientEquiv X T hadjust).symm (originalProjection X T h)) = points h
  rw [← he, MulEquiv.symm_apply_apply]
  rfl

set_option pp.maxSteps 20000 in
#check original_lattice_quotient_card
set_option pp.maxSteps 20000 in
#check original_center_order
set_option pp.maxSteps 20000 in
#check originalWeights
set_option pp.maxSteps 20000 in
#check original_weights_kernel
set_option pp.maxSteps 20000 in
#check original_points_kernel
set_option pp.maxSteps 20000 in
#check originalIntersectionCenterAction
set_option pp.maxSteps 20000 in
#check original_intersection_center_action_injective
set_option pp.maxSteps 20000 in
#check originalNormalizerCenterAction
set_option pp.maxSteps 20000 in
#check original_normalizer_center_action_injective
set_option pp.maxSteps 20000 in
#check original_normalizer_center_action_value
end Feit.E8A4OriginalCenterActionR50
