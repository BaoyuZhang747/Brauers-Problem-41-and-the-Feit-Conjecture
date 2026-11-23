import Feit.E8FiveOriginalPointFrobeniusR55

/-! Character evaluation for the SAME inverse-normalizer Frobenius twist.
The normalizer is supplied from the original positive-normalizer construction;
it is never replaced by another representative. Neither F(n)=n nor n^4=1
is needed. Original finite Carter/root-model identification remains separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8FiveOriginalTorusIterationR56
open TypeA4PairGlueLatticeR20 TypeA4PairPositiveLiftR20

variable {G : Type*} [Group G] (T : Subgroup G)
  (L : AddSubgroup WeightPair) {K : Type*} [Field K]
  (evaluation : T ≃* Multiplicative (L →+ Additive Kˣ))
  (weyl : Subgroup.normalizer (T : Set G) →* Equiv.Perm L)
  (F : T →* T) (p : ℕ)
  (hF : ∀ t x, (evaluation (F t)).toAdd x = p • (evaluation t).toAdd x)
  (hcovariance : ∀ n t x,
    (evaluation (T.normalizerMonoidHom n t)).toAdd (weyl n x) =
      (evaluation t).toAdd x)

/-- Literal restriction of Int(n^-1) followed by the original Frobenius. -/
def twistedTorus (n : Subgroup.normalizer (T : Set G)) : T →* T :=
  (T.normalizerMonoidHom n⁻¹).toMonoidHom.comp F

include hF hcovariance in
theorem evaluation_twistedTorus (n : Subgroup.normalizer (T : Set G))
    (t : T) (x : L) :
    (evaluation (twistedTorus T F n t)).toAdd x =
      p • (evaluation t).toAdd (weyl n x) := by
  have h := hcovariance n⁻¹ (F t) (weyl n x)
  have hw : weyl n⁻¹ (weyl n x) = x := by
    rw [map_inv]
    exact Equiv.symm_apply_apply (weyl n) x
  rw [hw] at h
  exact h.trans (hF t (weyl n x))

include hF hcovariance in
/-- All iterates act through the same normalizer's Weyl power, regardless
of how Frobenius acts on the chosen group representative. -/
theorem evaluation_twistedTorus_iterate
    (n : Subgroup.normalizer (T : Set G)) (f : ℕ) (t : T) (x : L) :
    (evaluation ((twistedTorus T F n)^[f] t)).toAdd x =
      p ^ f • (evaluation t).toAdd ((weyl n ^ f) x) := by
  induction f generalizing t x with
  | zero => simp
  | succ f ih =>
    rw [Function.iterate_succ_apply',
      evaluation_twistedTorus T L evaluation weyl F p hF hcovariance, ih]
    simp only [pow_succ (weyl n) f, Equiv.Perm.mul_apply,
      pow_succ' p f, mul_smul]

private theorem original_positive_power
    (n0 : Subgroup.normalizer (T : Set G))
    (hn0 : ∀ x : L, (weyl n0 x).val = positiveLift x.val)
    (a : ℕ) (x : L) :
    (weyl (n0 ^ a) x).val = (positiveLift.toEquiv ^ a) x.val := by
  induction a generalizing x with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, map_mul, Equiv.Perm.mul_apply, ih, hn0, pow_succ,
      Equiv.Perm.mul_apply]
    rfl

include hF hcovariance in
/-- The same e=1/3 correction returned upstream has exactly this original
positive-lattice action at every field degree; both glue orientations remain. -/
theorem original_positive_torus_iterate
    (n0 : Subgroup.normalizer (T : Set G))
    (hn0 : ∀ x : L, (weyl n0 x).val = positiveLift x.val)
    (e f : ℕ) (t : T) (x : L) :
    (evaluation ((twistedTorus T F (n0 ^ e))^[f] t)).toAdd x =
      p ^ f • (evaluation t).toAdd (weyl (n0 ^ (e * f)) x) ∧
    (weyl (n0 ^ (e * f)) x).val =
      (positiveLift.toEquiv ^ (e * f)) x.val := by
  constructor
  · have h := evaluation_twistedTorus_iterate T L evaluation weyl F p
      hF hcovariance (n0 ^ e) f t x
    simpa only [← map_pow, ← pow_mul] using h
  · exact original_positive_power T L weyl n0 hn0 (e * f) x

end Feit.E8FiveOriginalTorusIterationR56
