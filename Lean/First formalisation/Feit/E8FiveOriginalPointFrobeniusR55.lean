import Feit.E8FiveOriginalPositiveNormalizerR55
import Feit.TypeA4PairArbitraryPointFrobeniusR21
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! The SAME original torus point, not a chosen primitive-root substitute.
The original self-dual lattice derives quotient multiplier two OR three.
The original positive normalizer is constructed internally, then its first
or third power cancels actual p-Frobenius through the evaluation pairing.
No rational-point representative or group-order-four assertion is made. -/
noncomputable section
namespace Feit.E8FiveOriginalPointFrobeniusR55
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4LatticeDiscriminantR20 TypeA4LatticeOppositionR20
open TypeA4PairPositiveLiftR20 TypeA4PairE8ReflectionsR20 TypeA4PairRootDatumR21
open E8A4OriginalLatticeCoordinatesR50 E8A4OriginalNegativeGlueR50

private theorem original_slope (L : AddSubgroup WeightPair)
    (hroot : rootPair ≤ L)
    (hself : ∀ x : WeightPair, x ∈ L ↔
      ∀ y ∈ L, ∃ z : ℤ, pairForm x y = (z : ℚ)) :
    ∃ a : ℕ, (a = 2 ∨ a = 3) ∧
      ∀ x : L, discriminant x.val.2 = (a : ZMod 5) * discriminant x.val.1 := by
  rcases E8A4OriginalSelfDualGlueR50.original_self_dual_lattice_preimage
    L hroot hself with h | h
  · have hl : L = glued := h.trans positive_preimage
    subst L
    exact ⟨2, Or.inl rfl, fun x => (mem_glued x.val).mp x.property⟩
  · have hl : L = negativeGlued := h.trans negative_preimage
    refine ⟨3, Or.inr rfl, ?_⟩
    intro x
    have hx : x.val ∈ negativeGlued := hl ▸ x.property
    exact (mem_negativeGlued x.val).mp hx

private theorem original_point_scalar
    {H : Type*} [Group H] {L : AddSubgroup WeightPair}
    {A : Type*} [AddCommGroup A] (t : L →+ A)
    (hroot : rootPair.comap L.subtype ≤ t.ker)
    (action : H →* Equiv.Perm L) (n : H)
    (hn : ∀ x : L, (action n x).val = positiveLift x.val)
    (a : ℕ) (haa : (a : ZMod 5) * a = -1)
    (ha : ∀ x : L, discriminant x.val.2 = (a : ZMod 5) * discriminant x.val.1)
    (x : L) : t (action n x) = a • t x := by
  have hk : action n x - a • x ∈ rootPair.comap L.subtype := by
    change (action n x).val - a • x.val ∈ rootPair
    rw [rootPair_eq_kernel]
    change pairDiscriminant ((action n x).val - a • x.val) = 0
    rw [map_sub, map_nsmul, hn]
    apply Prod.ext
    · change discriminant x.val.2 - a • discriminant x.val.1 = 0
      rw [ha, nsmul_eq_mul, sub_self]
    · change discriminant (opposition x.val.1) - a • discriminant x.val.2 = 0
      rw [opposition_discriminant, ha, nsmul_eq_mul, ← mul_assoc, haa,
        neg_one_mul, sub_self]
  have ht : t (action n x - a • x) = 0 := hroot hk
  rw [map_sub, map_nsmul] at ht
  exact sub_eq_zero.mp ht

private theorem original_point_scalar_power
    {H : Type*} [Group H] {L : AddSubgroup WeightPair}
    {A : Type*} [AddCommGroup A] (t : L →+ A)
    (action : H →* Equiv.Perm L) (n : H) (a : ℕ)
    (ha : ∀ x, t (action n x) = a • t x) (e : ℕ) (x : L) :
    t (action (n ^ e) x) = (a ^ e : ℕ) • t x := by
  induction e generalizing x with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, map_mul, Equiv.Perm.mul_apply, ih, ha, pow_succ, mul_smul]

private theorem choose_original_power (a p : ℕ) (ha : a = 2 ∨ a = 3)
    (hp : orderOf (p : ZMod 5) = 4) :
    ∃ e : ℕ, (e = 1 ∨ e = 3) ∧ (p * a ^ e) % 5 = 1 := by
  have hp := ModFiveOrderFourR21.mod_eq_two_or_three p hp
  rcases ha with rfl | rfl
  · rcases hp with hp | hp
    · exact ⟨3, Or.inr rfl, by norm_num [Nat.mul_mod, hp]⟩
    · exact ⟨1, Or.inl rfl, by norm_num [Nat.mul_mod, hp]⟩
  · rcases hp with hp | hp
    · exact ⟨1, Or.inl rfl, by norm_num [Nat.mul_mod, hp]⟩
    · exact ⟨3, Or.inr rfl, by norm_num [Nat.mul_mod, hp]⟩

private theorem original_evaluation_order {H A : Type*} [Group H] [AddCommGroup A]
    (evaluation : H ≃* Multiplicative A) (s : H) :
    addOrderOf (evaluation s).toAdd = orderOf s := by
  exact MulEquiv.orderOf_eq evaluation s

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
  {K : Type*} [Field K]
  (evaluation : T ≃* Multiplicative (L →+ Additive Kˣ))
  (F : T →* T) (p : ℕ)
  (hF : ∀ t x, (evaluation (F t)).toAdd x = p • (evaluation t).toAdd x)
  (hcovariance : ∀ n t x,
    (evaluation (T.normalizerMonoidHom n t)).toAdd (weyl n x) =
      (evaluation t).toAdd x)
  (s : T) (horder : orderOf s = 5)
  (hrootKernel : rootPair.comap L.subtype ≤ ((evaluation s).toAdd).ker)
  (hp : orderOf (p : ZMod 5) = 4)

include hroot hself hreflection hbase hstable hcoverage hnorm hpairing
  hrootRepresentative hF hcovariance horder hrootKernel hp in
/-- Construct a positive normalizer on the SAME original data, and cancel
Frobenius on the SAME point through actual torus evaluation. -/
theorem exists_original_positive_frobenius_correction :
    ∃ n0 : Subgroup.normalizer (T : Set G),
      (∀ x : L, (weyl n0 x).val = positiveLift x.val) ∧
      weyl n0 ^ 4 = 1 ∧
      ∃ e : ℕ, (e = 1 ∨ e = 3) ∧
        (∀ x : L, PositivePairRoot x.val →
          PositivePairRoot (weyl (n0 ^ e) x).val) ∧
        F s = T.normalizerMonoidHom (n0 ^ e) s := by
  obtain ⟨n0, hn0, hfour, hpositive⟩ :=
    E8FiveOriginalPositiveNormalizerR55.exists_original_positive_normalizer
      T L hroot hself basis reflection hreflection roots hbase hstable hcoverage
      hnorm weyl pairing hpairing hrootRepresentative
  obtain ⟨a, ha, hslope⟩ := original_slope L hroot hself
  have haa : (a : ZMod 5) * a = -1 := by rcases ha with rfl | rfl <;> decide
  let t : L →+ Additive Kˣ := (evaluation s).toAdd
  have ht : ∀ x, t (weyl n0 x) = a • t x :=
    original_point_scalar t hrootKernel weyl n0 hn0 a haa hslope
  have hto : addOrderOf t = 5 := by
    simpa only [t] using
      (original_evaluation_order (H := T) (A := L →+ Additive Kˣ) evaluation s).trans horder
  obtain ⟨e, he, hmod⟩ := choose_original_power a p ha hp
  have hcancel (x : L) : p • t (weyl (n0 ^ e) x) = t x := by
    rw [original_point_scalar_power t weyl n0 a ht, ← mul_smul]
    have h := mod_addOrderOf_nsmul t (p * a ^ e)
    rw [hto, hmod, one_nsmul] at h
    exact (congrArg (fun f : L →+ Additive Kˣ => f x) h).symm
  refine ⟨n0, hn0, hfour, e, he, hpositive e, ?_⟩
  apply evaluation.injective
  apply Multiplicative.toAdd.injective
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := (weyl (n0 ^ e)).surjective x
  rw [hF, hcovariance]
  exact hcancel y

end Feit.E8FiveOriginalPointFrobeniusR55
