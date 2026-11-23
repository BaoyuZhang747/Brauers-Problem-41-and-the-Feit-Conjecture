import Feit.E8A4OriginalRootTransportR50
import Feit.E8A4OriginalRepresentativesR50
import Feit.E8A4OriginalCenterCoordinatesR50

/-! The original A4+A4 normalizer conclusion on the SAME X, T and factor
coordinates. Self-duality, the original simple-root basis, root representatives,
root-group covariance and torus evaluation are the precise structural inputs.
The glue choice, root criterion, turn lift, centre order and faithful quotient
action are all constructed by the retained original consumers. -/
noncomputable section
namespace Feit.E8A4OriginalConclusionR50
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4PairRootDatumR21 TypeA4PairE8ReflectionsR20
open E8A4OriginalLatticeCoordinatesR50 E8A4OriginalNormalizerQuotientR50
open E8A4OriginalCenterCoordinatesR50 E8A4OriginalCenterActionR50

variable {G : Type*} [Group G] (X : Subgroup G)

def naturalCenterPoints : Subgroup.normalizer (X : Set G) →*
    Equiv.Perm (Subgroup.center X) :=
  (MulAut.toPerm (Subgroup.center X)).comp
    ((MulAut.characteristic (Subgroup.center X)).comp X.normalizerMonoidHom)

theorem naturalCenterPoints_value (n : Subgroup.normalizer (X : Set G))
    (z : Subgroup.center X) :
    (naturalCenterPoints X n z).val.val = n.val * z.val.val * n.val⁻¹ := rfl

theorem natural_center_kernel : normalizerKernel X ≤ (naturalCenterPoints X).ker := by
  intro n hn
  change naturalCenterPoints X n = 1
  apply Equiv.ext
  intro z
  apply Subtype.ext
  apply Subtype.ext
  change n.val * z.val.val * n.val⁻¹ = z.val.val
  have hc : n.val * z.val.val = z.val.val * n.val :=
    congrArg (fun x : X => (x : G)) ((Subgroup.mem_center_iff.mp z.property) ⟨n.val, hn⟩)
  rw [hc, mul_inv_cancel_right]

def naturalCenterAction :
    (Subgroup.normalizer (X : Set G) ⧸ normalizerKernel X) →*
      Equiv.Perm (Subgroup.center X) :=
  QuotientGroup.lift (normalizerKernel X) (naturalCenterPoints X) (natural_center_kernel X)

theorem naturalCenterAction_value (n : Subgroup.normalizer (X : Set G))
    (z : Subgroup.center X) :
    (naturalCenterAction X (QuotientGroup.mk' (normalizerKernel X) n) z).val.val =
      n.val * z.val.val * n.val⁻¹ := rfl

variable {F : Type*} [Field F] [IsSepClosed F] [NeZero (5 : F)]
  (T : Subgroup G) (L : AddSubgroup WeightPair) (N : Normalization L)
  (S : E8A4OriginalNormalizerActionR50.Source (intersectionKernel X T))
  (hZT : ∀ z : Subgroup.center X, z.val.val ∈ T)
  (evaluation : T ≃* (Multiplicative L →* Fˣ))
  (hrootKernel : ∀ t : T, t ∈ (centerInclusion X T hZT).range ↔
    ∀ a : L, a.val ∈ rootPair → evaluation t (Multiplicative.ofAdd a) = 1)
  (action : intersection X T →* Equiv.Perm L)
  (haction : ∀ h a, (N.equivalence (action h a)).val =
    S.rootAction h (N.equivalence a).val)
  (hpair : ∀ h z a,
    evaluation (centerInclusion X T hZT (originalCenterPoints X T h z))
      (Multiplicative.ofAdd (action h a)) =
    evaluation (centerInclusion X T hZT z) (Multiplicative.ofAdd a))
  (hadjust : ∀ n : G, n ∈ Subgroup.normalizer (X : Set G) →
    ∃ x ∈ X, x * n ∈ Subgroup.normalizer (T : Set G))

include hrootKernel haction hpair hadjust in
theorem original_natural_center_action_faithful : Function.Injective (naturalCenterAction X) := by
  let C := originalCenterSource X T hZT L evaluation hrootKernel
  let e := originalQuotientCoordinate L N
  have hp := original_quotient_evaluation_covariance X T hZT L evaluation hrootKernel
    N S action haction hpair
  let a := originalNormalizerCenterAction X T S C e (originalCenterPoints X T) hp hadjust
  have he : naturalCenterAction X = a := by
    apply MonoidHom.ext
    intro y
    obtain ⟨h, rfl⟩ := original_projection_surjective X T hadjust y
    change naturalCenterAction X (originalProjection X T h) =
      originalNormalizerCenterAction X T S C e (originalCenterPoints X T) hp hadjust
        (originalProjection X T h)
    rw [original_normalizer_center_action_value]
    rfl
  rw [he]
  exact original_normalizer_center_action_injective X T S C e
    (originalCenterPoints X T) hp hadjust

end Feit.E8A4OriginalConclusionR50

namespace Feit.E8A4OriginalConclusionR50
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4PairRootDatumR21 TypeA4PairE8ReflectionsR20
open E8A4OriginalLatticeCoordinatesR50 E8A4OriginalNormalizerQuotientR50
open E8A4OriginalCenterCoordinatesR50 E8A4OriginalRepresentativesR50

variable {G F R : Type*} [Group G] [Field F] [IsSepClosed F] [NeZero (5 : F)]
  (X T : Subgroup G) (L : AddSubgroup WeightPair)
  (hroot : rootPair ≤ L)
  (hself : ∀ x : WeightPair, x ∈ L ↔ ∀ y ∈ L, ∃ z : ℤ, pairForm x y = (z : ℚ))
  (basis : glued ≃+ L) (reflection : Fin 8 → Equiv.Perm L)
  (hreflection : ∀ i x, basis (simpleReflection i x) = reflection i (basis x))
  (roots : Set L) (hbase : ∀ i, basis (basisRoot i).val ∈ roots)
  (hstable : ∀ i x, x ∈ roots → reflection i x ∈ roots)
  (hcoverage : ∀ x ∈ roots, ∃ w : List (Fin 8), ∃ i : Fin 8,
    x = E8A4OriginalRootTransportR50.originalWord reflection w (basis (basisRoot i).val))
  (hnorm : ∀ x : glued, pairForm (basis x).val (basis x).val = pairForm x.val x.val)
  (weyl : Subgroup.normalizer (T : Set G) →* Equiv.Perm L)
  (pairing : L → L → ℤ)
  (hpairing : ∀ x y : L, (pairing x y : ℚ) = pairForm x.val y.val)
  (hrootRepresentative : ∀ r ∈ roots, ∃ n : Subgroup.normalizer (T : Set G),
    ∀ x : L, weyl n x = x - pairing r x • r)
  (U : R → Subgroup G) (hX : X = T ⊔ ⨆ r, U r) (turnRoots : R ≃ R)
  (hrootCovariance : ∀ n : Subgroup.normalizer (T : Set G),
    weyl n = (originalNormalization L hroot hself).turn.toEquiv →
    ∀ r, (U r).map (MulAut.conj n.val).toMonoidHom = U (turnRoots r))
  (S : E8A4OriginalNormalizerActionR50.Source (intersectionKernel X T))
  (hrestriction : ∀ h x,
    ((originalNormalization L hroot hself).equivalence (intersectionAction T weyl X h x)).val =
    S.rootAction h ((originalNormalization L hroot hself).equivalence x).val)
  (linear : intersection X T → WeightPair →+ WeightPair)
  (hlinear : ∀ h x, linear h x = S.rootAction h x)
  (hadjust : ∀ n : G, n ∈ Subgroup.normalizer (X : Set G) →
    ∃ x ∈ X, x * n ∈ Subgroup.normalizer (T : Set G))
  (hZT : ∀ z : Subgroup.center X, z.val.val ∈ T)
  (evaluation : T ≃* (Multiplicative L →* Fˣ))
  (hrootKernel : ∀ t : T, t ∈ (centerInclusion X T hZT).range ↔
    ∀ a : L, a.val ∈ rootPair → evaluation t (Multiplicative.ofAdd a) = 1)
  (hpair : ∀ h z a,
    evaluation (centerInclusion X T hZT (originalCenterPoints X T h z))
      (Multiplicative.ofAdd (intersectionAction T weyl X h a)) =
    evaluation (centerInclusion X T hZT z) (Multiplicative.ofAdd a))

include hroot hself hreflection hbase hstable hcoverage hnorm hpairing hrootRepresentative
  hX hrootCovariance hrestriction hlinear hadjust hZT evaluation hrootKernel hpair in
/-- All displayed original conclusions, for the literal original quarter-turn
and EVERY representative. No normalization, root criterion or lift is an input. -/
theorem original_a4_normalizer :
    Nat.card (Subgroup.center X) = 5 ∧
    Nat.card (Subgroup.normalizer (X : Set G) ⧸ normalizerKernel X) = 4 ∧
    IsCyclic (Subgroup.normalizer (X : Set G) ⧸ normalizerKernel X) ∧
    Function.Injective (naturalCenterAction X) ∧
    ∃ w : L ≃+ L,
      (∀ x : L, (w x).val = (x.val.2, -x.val.1)) ∧
      (∀ x : L, w (w x) = -x) ∧
      (∃ n : Subgroup.normalizer (T : Set G), weyl n = w.toEquiv) ∧
      ∀ n : Subgroup.normalizer (T : Set G), weyl n = w.toEquiv →
        ∃ hnX : n.val ∈ Subgroup.normalizer (X : Set G),
          orderOf (QuotientGroup.mk' (normalizerKernel X) ⟨n.val, hnX⟩) = 4 ∧
          Subgroup.zpowers (QuotientGroup.mk' (normalizerKernel X) ⟨n.val, hnX⟩) = ⊤ := by
  let N := originalNormalization L hroot hself
  have hr : ∀ x : L, x ∈ roots ↔ pairForm x.val x.val = 2 := fun x =>
    E8A4OriginalRootTransportR50.original_norm_two_iff basis reflection hreflection
      roots hbase hstable hcoverage (fun x : L => pairForm x.val x.val) hnorm x
  have hc := original_normalizer_cyclic_four N T weyl roots hr pairing hpairing
    hrootRepresentative X U hX turnRoots hrootCovariance S hrestriction linear hlinear hadjust
  refine ⟨E8A4OriginalCenterCoordinatesR50.original_center_card X T hZT L evaluation hrootKernel N,
    hc.1, hc.2, ?_, N.turn, N.turn_value, N.original_turn_square, ?_, ?_⟩
  · exact original_natural_center_action_faithful X T L N S hZT evaluation hrootKernel
      (intersectionAction T weyl X) hrestriction hpair hadjust
  · exact original_turn_in_weyl N T weyl roots hr pairing hpairing hrootRepresentative
  · intro n hn
    exact original_every_representative_generates N T weyl X U hX turnRoots hrootCovariance
      S hrestriction linear hlinear hadjust n hn

set_option pp.maxSteps 20000 in
#check naturalCenterPoints
set_option pp.maxSteps 20000 in
#check naturalCenterPoints_value
set_option pp.maxSteps 20000 in
#check natural_center_kernel
set_option pp.maxSteps 20000 in
#check naturalCenterAction
set_option pp.maxSteps 20000 in
#check naturalCenterAction_value
set_option pp.maxSteps 20000 in
#check original_natural_center_action_faithful
set_option pp.maxSteps 20000 in
#check original_a4_normalizer
end Feit.E8A4OriginalConclusionR50
