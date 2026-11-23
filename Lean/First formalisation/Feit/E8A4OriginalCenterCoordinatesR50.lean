import Feit.E8A4OriginalLatticeCoordinatesR50
import Feit.E8A4OriginalCenterActionR50
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Algebra.Group.Equiv.TypeTags

/-! The centre here is literally Z(X). Its inclusion in T, its conjugation
action, and the quotient of the SAME original lattice are fixed canonically.
Primitive torus evaluation/covariance and the common root kernel supply the
inputs; centre order and faithful quotient action are derived. -/
noncomputable section
namespace Feit.E8A4OriginalCenterCoordinatesR50
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4PairQuotientQuarterTurnR20
open E8A4OriginalLatticeCoordinatesR50 E8A4OriginalNormalizerQuotientR50
open E8A4OriginalCenterActionR50

abbrev OriginalQuotient (L : AddSubgroup WeightPair) := L ⧸ rootPair.comap L.subtype

def latticeProjection (L : AddSubgroup WeightPair) :
    Multiplicative L →* Multiplicative (OriginalQuotient L) :=
  (QuotientAddGroup.mk' (rootPair.comap L.subtype)).toMultiplicative

theorem latticeProjection_surjective (L : AddSubgroup WeightPair) :
    Function.Surjective (latticeProjection L) := by
  intro q
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective (rootPair.comap L.subtype) q.toAdd
  exact ⟨Multiplicative.ofAdd a, congrArg Multiplicative.ofAdd ha⟩

theorem latticeProjection_kernel (L : AddSubgroup WeightPair) (a : L) :
    Multiplicative.ofAdd a ∈ (latticeProjection L).ker ↔ a.val ∈ rootPair := by
  change QuotientAddGroup.mk' (rootPair.comap L.subtype) a = 0 ↔ _
  exact QuotientAddGroup.eq_zero_iff a

variable {G F : Type*} [Group G] [Field F] [IsSepClosed F] [NeZero (5 : F)]
  (X T : Subgroup G)
  (hZT : ∀ z : Subgroup.center X, z.val.val ∈ T)

def centerInclusion : Subgroup.center X →* T where
  toFun z := ⟨z.val.val, hZT z⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem centerInclusion_injective : Function.Injective (centerInclusion X T hZT) := by
  intro z z' h
  have hv : z.val.val = z'.val.val := congrArg (fun t : T => (t : G)) h
  exact Subtype.ext (Subtype.ext hv)

def originalCenterPoints : intersection X T →* Equiv.Perm (Subgroup.center X) :=
  (MulAut.toPerm (Subgroup.center X)).comp ((MulAut.characteristic (Subgroup.center X)).comp
    (X.normalizerMonoidHom.comp (Subgroup.inclusion inf_le_left)))

theorem originalCenterPoints_value (h : intersection X T) (z : Subgroup.center X) :
    (originalCenterPoints X T h z).val.val = h.val * z.val.val * h.val⁻¹ := rfl

variable (L : AddSubgroup WeightPair)
  (evaluation : T ≃* (Multiplicative L →* Fˣ))
  (hrootKernel : ∀ t : T, t ∈ (centerInclusion X T hZT).range ↔
    ∀ a : L, a.val ∈ rootPair → evaluation t (Multiplicative.ofAdd a) = 1)

def originalCenterSource : E8A4OriginalCenterEvaluationR50.Source
    (A := Multiplicative L) (Q := Multiplicative (OriginalQuotient L))
    (T := T) (Z := Subgroup.center X) (F := F) where
  latticeQuotient := latticeProjection L
  quotient_surjective := latticeProjection_surjective L
  torusEvaluation := evaluation
  inclusion := centerInclusion X T hZT
  inclusion_injective := centerInclusion_injective X T hZT
  root_kernel t := by
    rw [hrootKernel t]
    constructor
    · intro h a ha
      exact h a.toAdd ((latticeProjection_kernel L a.toAdd).mp ha)
    · intro h a ha
      exact h (Multiplicative.ofAdd a) ((latticeProjection_kernel L a).mpr ha)

def originalQuotientCoordinate (N : Normalization L) :
    Multiplicative (OriginalQuotient L) ≃ GlueQuotient :=
  Multiplicative.toAdd.trans N.quotientEquiv.toEquiv

variable (N : Normalization L)
  (S : E8A4OriginalNormalizerActionR50.Source (intersectionKernel X T))
  (action : intersection X T →* Equiv.Perm L)
  (haction : ∀ h a, (N.equivalence (action h a)).val =
    S.rootAction h (N.equivalence a).val)

include haction in
theorem original_weights_projection (h : intersection X T) (a : L) :
    originalWeights X T S (originalQuotientCoordinate L N) h
      (latticeProjection L (Multiplicative.ofAdd a)) =
      latticeProjection L (Multiplicative.ofAdd (action h a)) := by
  apply (originalQuotientCoordinate L N).injective
  change (originalQuotientCoordinate L N)
      ((originalQuotientCoordinate L N).symm
        (S.quotientAction h ((originalQuotientCoordinate L N)
          (latticeProjection L (Multiplicative.ofAdd a))))) = _
  rw [Equiv.apply_symm_apply]
  change S.quotientAction h
      (N.quotientEquiv (QuotientAddGroup.mk' (rootPair.comap L.subtype) a)) =
    N.quotientEquiv (QuotientAddGroup.mk' (rootPair.comap L.subtype) (action h a))
  rw [N.quotientEquiv_mk, N.quotientEquiv_mk, S.descent]
  congr 1
  exact Subtype.ext (haction h a).symm

variable (hpair : ∀ h z a,
  evaluation (centerInclusion X T hZT (originalCenterPoints X T h z))
    (Multiplicative.ofAdd (action h a)) =
  evaluation (centerInclusion X T hZT z) (Multiplicative.ofAdd a))

include haction hpair in
theorem original_quotient_evaluation_covariance (h : intersection X T)
    (z : Subgroup.center X) (q : Multiplicative (OriginalQuotient L)) :
    (originalCenterSource X T hZT L evaluation hrootKernel).centerEvaluation
      (originalCenterPoints X T h z)
      (originalWeights X T S (originalQuotientCoordinate L N) h q) =
    (originalCenterSource X T hZT L evaluation hrootKernel).centerEvaluation z q := by
  obtain ⟨a, rfl⟩ := latticeProjection_surjective L q
  have hp := original_weights_projection X T L N S action haction h a.toAdd
  change originalWeights X T S (originalQuotientCoordinate L N) h
    (latticeProjection L a) =
    latticeProjection L (Multiplicative.ofAdd (action h a.toAdd)) at hp
  rw [hp]
  change (originalCenterSource X T hZT L evaluation hrootKernel).pointCharacter
      (originalCenterPoints X T h z)
      ((originalCenterSource X T hZT L evaluation hrootKernel).latticeQuotient
        (Multiplicative.ofAdd (action h a.toAdd))) =
    (originalCenterSource X T hZT L evaluation hrootKernel).pointCharacter z
      ((originalCenterSource X T hZT L evaluation hrootKernel).latticeQuotient a)
  rw [E8A4OriginalCenterEvaluationR50.Source.pointCharacter_apply,
    E8A4OriginalCenterEvaluationR50.Source.pointCharacter_apply]
  exact hpair h z a.toAdd

include hZT evaluation hrootKernel N in
theorem original_center_card : Nat.card (Subgroup.center X) = 5 :=
  original_center_order (originalCenterSource X T hZT L evaluation hrootKernel)
    (originalQuotientCoordinate L N)

set_option pp.maxSteps 20000 in
#check OriginalQuotient
set_option pp.maxSteps 20000 in
#check latticeProjection
set_option pp.maxSteps 20000 in
#check latticeProjection_surjective
set_option pp.maxSteps 20000 in
#check latticeProjection_kernel
set_option pp.maxSteps 20000 in
#check centerInclusion
set_option pp.maxSteps 20000 in
#check centerInclusion_injective
set_option pp.maxSteps 20000 in
#check originalCenterPoints
set_option pp.maxSteps 20000 in
#check originalCenterPoints_value
set_option pp.maxSteps 20000 in
#check originalCenterSource
set_option pp.maxSteps 20000 in
#check originalQuotientCoordinate
set_option pp.maxSteps 20000 in
#check original_weights_projection
set_option pp.maxSteps 20000 in
#check original_quotient_evaluation_covariance
set_option pp.maxSteps 20000 in
#check original_center_card
end Feit.E8A4OriginalCenterCoordinatesR50
