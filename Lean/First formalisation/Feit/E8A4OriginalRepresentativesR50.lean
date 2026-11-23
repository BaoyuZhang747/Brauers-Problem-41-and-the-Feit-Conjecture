import Feit.E8A4OriginalTurnCoordinatesR50
import Feit.E8A4OriginalNormalizerOrientationR50
import Feit.E8A4OriginalRootNormalizerR50
import Feit.TypeA4PairRootDatumR21

/-! First form the original Weyl word in N_G(T). Root-group covariance then
puts every representative of that SAME turn in N_G(X), before using the
smaller intersection's normalizer source. The ambient E8 reflections are
never assumed to lie in that intersection. -/
noncomputable section
namespace Feit.E8A4OriginalRepresentativesR50
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4PairE8BasisR20 TypeA4PairE8ReflectionsR20 TypeA4PairRootDatumR21
open TypeA4PairGlueReflectionR20 E8A4OriginalLatticeCoordinatesR50
open E8A4OriginalTurnCoordinatesR50 E8A4OriginalNormalizerQuotientR50

variable {L : AddSubgroup WeightPair} (N : Normalization L)

theorem original_coordinate_form (x y : L) :
    pairForm (N.equivalence x).val (N.equivalence y).val = pairForm x.val y.val := by
  rcases N.coordinate_value with h | h
  · rw [h x, h y]
  · rw [h x, h y]
    change TypeA4LatticeRationalFormR20.form x.val.1 y.val.1 +
      TypeA4LatticeRationalFormR20.form (-x.val.2) (-y.val.2) = _
    simp only [map_neg, AddMonoidHom.neg_apply, neg_neg]
    rfl

variable {G : Type*} [Group G] (T : Subgroup G)
  (weyl : Subgroup.normalizer (T : Set G) →* Equiv.Perm L)
  (roots : Set L)
  (hroots : ∀ x : L, x ∈ roots ↔ pairForm x.val x.val = 2)
  (pairing : L → L → ℤ)
  (hpairing : ∀ x y : L, (pairing x y : ℚ) = pairForm x.val y.val)
  (hrootRepresentative : ∀ r ∈ roots, ∃ n : Subgroup.normalizer (T : Set G),
    ∀ x : L, weyl n x = x - pairing r x • r)

include hroots hpairing hrootRepresentative in
theorem original_simple_representatives : ∀ i : Fin 8,
    ∃ n : Subgroup.normalizer (T : Set G), ∀ x : L,
      N.equivalence (weyl n x) = simpleReflection i (N.equivalence x) := by
  intro i
  let r : L := N.equivalence.symm (basisRoot i).val
  have hr : r ∈ roots := (hroots r).mpr (by
    have hf := original_coordinate_form N r r
    rw [show N.equivalence r = (basisRoot i).val from N.equivalence.apply_symm_apply _] at hf
    exact hf.symm.trans (basisRoot i).property)
  obtain ⟨n, hn⟩ := hrootRepresentative r hr
  refine ⟨n, fun x => ?_⟩
  have hp : pairing r x = pairingHom (N.equivalence r) (N.equivalence x) := by
    apply Int.cast_injective (α := ℚ)
    rw [hpairing, pairingHom_cast, formHom_apply, original_coordinate_form]
  rw [hn, map_sub, map_zsmul, hp]
  have hr' : N.equivalence r = (basisRoot i).val := N.equivalence.apply_symm_apply _
  rw [hr']
  rfl

include hroots hpairing hrootRepresentative in
theorem original_turn_in_weyl : ∃ n : Subgroup.normalizer (T : Set G),
    weyl n = N.turn.toEquiv :=
  original_turn_representative N weyl
    (original_simple_representatives N T weyl roots hroots pairing hpairing hrootRepresentative)

variable {R : Type*} (X : Subgroup G) (U : R → Subgroup G)
  (hX : X = T ⊔ ⨆ r, U r) (turnRoots : R ≃ R)
  (hrootCovariance : ∀ n : Subgroup.normalizer (T : Set G), weyl n = N.turn.toEquiv →
    ∀ r, (U r).map (MulAut.conj n.val).toMonoidHom = U (turnRoots r))

include hX hrootCovariance in
theorem original_every_representative_normalizes (n : Subgroup.normalizer (T : Set G))
    (hn : weyl n = N.turn.toEquiv) : n.val ∈ Subgroup.normalizer (X : Set G) :=
  E8A4OriginalRootNormalizerR50.original_representative_normalizes X T U hX
    n.val n.property turnRoots (hrootCovariance n hn)

def intersectionAction : intersection X T →* Equiv.Perm L :=
  weyl.comp (Subgroup.inclusion inf_le_right)

variable (S : E8A4OriginalNormalizerActionR50.Source (intersectionKernel X T))
  (hrestriction : ∀ h x, (N.equivalence (intersectionAction T weyl X h x)).val =
    S.rootAction h (N.equivalence x).val)
  (linear : intersection X T → WeightPair →+ WeightPair)
  (hlinear : ∀ h x, linear h x = S.rootAction h x)
  (hadjust : ∀ n : G, n ∈ Subgroup.normalizer (X : Set G) →
    ∃ x ∈ X, x * n ∈ Subgroup.normalizer (T : Set G))

include hX hrootCovariance hrestriction hlinear hadjust in
theorem original_every_representative_generates (n : Subgroup.normalizer (T : Set G))
    (hn : weyl n = N.turn.toEquiv) :
    ∃ hnX : n.val ∈ Subgroup.normalizer (X : Set G),
      orderOf (QuotientGroup.mk' (normalizerKernel X) ⟨n.val, hnX⟩) = 4 ∧
      Subgroup.zpowers (QuotientGroup.mk' (normalizerKernel X) ⟨n.val, hnX⟩) = ⊤ := by
  have hnX := original_every_representative_normalizes N T weyl X U hX turnRoots
    hrootCovariance n hn
  let h : intersection X T := ⟨n.val, hnX, n.property⟩
  have ha : intersectionAction T weyl X h = N.turn.toEquiv := hn
  have ho := original_normalized_turn N (intersectionAction T weyl X)
    (intersectionKernel X T) S hrestriction h ha (linear h) (hlinear h)
  have hc := E8A4OriginalNormalizerOrientationR50.original_both_orientations X T S hadjust h ho
  exact ⟨hnX, hc.2.2⟩

include hroots hpairing hrootRepresentative hX hrootCovariance hrestriction hlinear hadjust in
theorem original_normalizer_cyclic_four :
    Nat.card (Subgroup.normalizer (X : Set G) ⧸ normalizerKernel X) = 4 ∧
    IsCyclic (Subgroup.normalizer (X : Set G) ⧸ normalizerKernel X) := by
  obtain ⟨n, hn⟩ := original_turn_in_weyl N T weyl roots hroots pairing hpairing hrootRepresentative
  have hnX := original_every_representative_normalizes N T weyl X U hX turnRoots
    hrootCovariance n hn
  let h : intersection X T := ⟨n.val, hnX, n.property⟩
  have ha : intersectionAction T weyl X h = N.turn.toEquiv := hn
  have ho := original_normalized_turn N (intersectionAction T weyl X)
    (intersectionKernel X T) S hrestriction h ha (linear h) (hlinear h)
  have hc := E8A4OriginalNormalizerOrientationR50.original_both_orientations X T S hadjust h ho
  exact ⟨hc.1, hc.2.1⟩

set_option pp.maxSteps 20000 in
#check original_coordinate_form
set_option pp.maxSteps 20000 in
#check original_simple_representatives
set_option pp.maxSteps 20000 in
#check original_turn_in_weyl
set_option pp.maxSteps 20000 in
#check original_every_representative_normalizes
set_option pp.maxSteps 20000 in
#check intersectionAction
set_option pp.maxSteps 20000 in
#check original_every_representative_generates
set_option pp.maxSteps 20000 in
#check original_normalizer_cyclic_four
end Feit.E8A4OriginalRepresentativesR50
