import Feit.E8A4OriginalRepresentativesR50
import Feit.E8A4OriginalRootTransportR50
import Feit.TypeA4PairPositiveLiftReflectionWordR20

/-! Construct the positive correction in the SAME original torus normalizer.
The original quarter-turn is orientation-corrected by the retained R50 proof.
First-factor reversal commutes with both possible lattice normalizations, so
the product has the literal original action (x,y) -> (y,opposition x).
Only the lattice action has fourth power one. No geometric representative
order, Frobenius fixedness, rational lift or finite Carter identification is
asserted. The original torus point and its Frobenius correction are separate.
-/
noncomputable section
namespace Feit.E8FiveOriginalPositiveNormalizerR55
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4LatticeOppositionR20 TypeA4PairPositiveLiftR20
open TypeA4PairPositiveLiftReflectionWordR20 TypeA4PairE8ReflectionsR20
open TypeA4PairRootDatumR21 E8A4OriginalLatticeCoordinatesR50
open E8A4OriginalTurnCoordinatesR50 E8A4OriginalRepresentativesR50

private theorem original_first_reversal
    {H : Type*} [Group H] {L : AddSubgroup WeightPair}
    (N : Normalization L) (action : H →* Equiv.Perm L)
    (hsimple : ∀ i : Fin 8, ∃ h : H, ∀ x : L,
      N.equivalence (action h x) = simpleReflection i (N.equivalence x)) :
    ∃ r : H, ∀ x : L, (action r x).val = (reversal x.val.1, x.val.2) := by
  obtain ⟨r, hr⟩ := original_word_representative N action hsimple reversalWord
  refine ⟨r, ?_⟩
  intro x
  have h := congrArg Subtype.val (hr x)
  rw [wordAction_reversal_value] at h
  rcases N.coordinate_value with hN | hN
  · simpa only [hN] using h
  · rw [hN, hN] at h
    change ((action r x).val.1, -(action r x).val.2) =
      (reversal x.val.1, -x.val.2) at h
    have hfirst : (action r x).val.1 = reversal x.val.1 :=
      congrArg (fun z : WeightPair => z.1) h
    have hsecond : -(action r x).val.2 = -x.val.2 :=
      congrArg (fun z : WeightPair => z.2) h
    exact Prod.ext hfirst (neg_injective hsecond)

private theorem original_positive_power_value
    {H : Type*} [Group H] {L : AddSubgroup WeightPair}
    (action : H →* Equiv.Perm L) (n : H)
    (hn : ∀ x : L, (action n x).val = positiveLift x.val)
    (e : ℕ) (x : L) :
    (action (n ^ e) x).val = (positiveLift.toEquiv ^ e) x.val := by
  induction e generalizing x with
  | zero => simp only [pow_zero, map_one, Equiv.Perm.one_apply]
  | succ e ih =>
    rw [pow_succ, map_mul, Equiv.Perm.mul_apply, ih, hn, pow_succ]
    rfl

variable {G : Type*} [Group G] (T : Subgroup G) (L : AddSubgroup WeightPair)
  (hroot : rootPair ≤ L)
  (hself : ∀ x : WeightPair, x ∈ L ↔
    ∀ y ∈ L, ∃ z : ℤ, pairForm x y = (z : ℚ))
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

include hroot hself hreflection hbase hstable hcoverage hnorm hpairing
  hrootRepresentative in
/-- The SAME original root representatives construct one positive normalizer.
The positivity conclusion is in the given original factor coordinates, in
both glue orientations. It does not identify an arbitrary existing element.
-/
theorem exists_original_positive_normalizer :
    ∃ n : Subgroup.normalizer (T : Set G),
      (∀ x : L, (weyl n x).val = positiveLift x.val) ∧
      weyl n ^ 4 = 1 ∧
      (∀ e : ℕ, ∀ x : L, PositivePairRoot x.val →
        PositivePairRoot (weyl (n ^ e) x).val) := by
  let N := originalNormalization L hroot hself
  have hr : ∀ x : L, x ∈ roots ↔ pairForm x.val x.val = 2 := fun x =>
    E8A4OriginalRootTransportR50.original_norm_two_iff basis reflection hreflection
      roots hbase hstable hcoverage (fun x : L => pairForm x.val x.val) hnorm x
  have hsimple := original_simple_representatives N T weyl roots hr
    pairing hpairing hrootRepresentative
  obtain ⟨q, hq⟩ := original_turn_in_weyl N T weyl roots hr
    pairing hpairing hrootRepresentative
  obtain ⟨r, hr⟩ := original_first_reversal N weyl hsimple
  let n := q * r
  have hn : ∀ x : L, (weyl n x).val = positiveLift x.val := by
    intro x
    change (weyl (q * r) x).val = _
    rw [map_mul, Equiv.Perm.mul_apply, hq]
    change (N.turn (weyl r x)).val = _
    rw [N.turn_value, hr]
    rfl
  refine ⟨n, hn, ?_, ?_⟩
  · apply Equiv.ext
    intro x
    apply Subtype.ext
    have h := original_positive_power_value weyl n hn 4 x
    rw [map_pow, positiveLift_four] at h
    exact h
  · intro e x hx
    rw [original_positive_power_value weyl n hn e x]
    exact positiveLift_power_positive e x.val hx

end Feit.E8FiveOriginalPositiveNormalizerR55
