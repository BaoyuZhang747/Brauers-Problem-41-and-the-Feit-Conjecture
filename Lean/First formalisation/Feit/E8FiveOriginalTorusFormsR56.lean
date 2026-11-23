import Feit.E8FiveOriginalTorusIterationR56

/-! The split and opposition character-lattice actions of the SAME original
inverse-normalizer twist. No matrix representative is substituted, and no
F(n0)=n0 or group fourth power is assumed. These are torus-action deductions;
the actual connected reductive centralizer model and finite-form theorem
application remain separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8FiveOriginalTorusFormsR56
open TypeA4PairGlueLatticeR20 TypeA4PairPositiveLiftR20
open TypeA4LatticeOppositionR20 E8FiveOriginalTorusIterationR56

variable {G : Type*} [Group G] (T : Subgroup G)
  (L : AddSubgroup WeightPair) {K : Type*} [Field K]
  (evaluation : T ≃* Multiplicative (L →+ Additive Kˣ))
  (weyl : Subgroup.normalizer (T : Set G) →* Equiv.Perm L)
  (F : T →* T) (p : ℕ)
  (hF : ∀ t x, (evaluation (F t)).toAdd x = p • (evaluation t).toAdd x)
  (hcovariance : ∀ n t x,
    (evaluation (T.normalizerMonoidHom n t)).toAdd (weyl n x) =
      (evaluation t).toAdd x)
  (n0 : Subgroup.normalizer (T : Set G))
  (hn0 : ∀ x : L, (weyl n0 x).val = positiveLift x.val)

include hF hcovariance hn0 in
private theorem original_action_four : weyl n0 ^ 4 = 1 := by
  apply Equiv.ext
  intro x
  apply Subtype.ext
  have h := (original_positive_torus_iterate T L evaluation weyl F p
    hF hcovariance n0 hn0 1 4 1 x).2
  rw [Nat.one_mul, map_pow] at h
  rw [h, positiveLift_four]
  rfl

include hF hcovariance hn0 in
private theorem original_action_two (x : L) :
    (weyl (n0 ^ 2) x).val = (opposition x.val.1, opposition x.val.2) := by
  have h := (original_positive_torus_iterate T L evaluation weyl F p
    hF hcovariance n0 hn0 1 2 1 x).2
  rw [Nat.one_mul] at h
  exact h.trans (by rfl)

private theorem fourth_power_of_power {H : Type*} [Group H]
    (g : H) (hg : g ^ 4 = 1) (e : ℕ) : (g ^ e) ^ 4 = 1 := by
  rw [← pow_mul, Nat.mul_comm e 4, pow_mul, hg, one_pow]

include hF hcovariance hn0 in
/-- Every degree divisible by four has the split action on the given torus
character lattice. The same n0 and any supplied orientation exponent are used. -/
theorem original_split_torus_action (e f : ℕ) (hf : 4 ∣ f) (t : T) (x : L) :
    (evaluation ((twistedTorus T F (n0 ^ e))^[f] t)).toAdd x =
      p ^ f • (evaluation t).toAdd x := by
  obtain ⟨m, rfl⟩ := hf
  have hfour := original_action_four T L evaluation weyl F p hF hcovariance n0 hn0
  have he4 : weyl (n0 ^ e) ^ 4 = 1 := by
    rw [map_pow]
    exact fourth_power_of_power (weyl n0) hfour e
  have h := evaluation_twistedTorus_iterate T L evaluation weyl F p
    hF hcovariance (n0 ^ e) (4 * m) t x
  simpa only [pow_mul, he4, one_pow, Equiv.Perm.one_apply] using h

include hF hcovariance hn0 in
/-- At degree two modulo four, either original orientation has opposition on
both given A4 factors. The evaluation is on an actual element of the SAME L. -/
theorem original_opposition_torus_action (e m : ℕ) (he : e = 1 ∨ e = 3)
    (t : T) (x : L) :
    (evaluation ((twistedTorus T F (n0 ^ e))^[4 * m + 2] t)).toAdd x =
      p ^ (4 * m + 2) • (evaluation t).toAdd (weyl (n0 ^ 2) x) ∧
    (weyl (n0 ^ 2) x).val = (opposition x.val.1, opposition x.val.2) := by
  have hfour := original_action_four T L evaluation weyl F p hF hcovariance n0 hn0
  have he4 : weyl (n0 ^ e) ^ 4 = 1 := by
    rw [map_pow]
    exact fourth_power_of_power (weyl n0) hfour e
  have he2 : weyl (n0 ^ e) ^ 2 = weyl (n0 ^ 2) := by
    simp only [map_pow, ← pow_mul]
    rcases he with rfl | rfl
    · rfl
    · change weyl n0 ^ (4 + 2) = weyl n0 ^ 2
      rw [pow_add, hfour, one_mul]
  have hw : weyl (n0 ^ e) ^ (4 * m + 2) = weyl (n0 ^ 2) := by
    rw [pow_add, pow_mul, he4, one_pow, one_mul, he2]
  have h := evaluation_twistedTorus_iterate T L evaluation weyl F p
    hF hcovariance (n0 ^ e) (4 * m + 2) t x
  rw [hw] at h
  exact ⟨h, original_action_two T L evaluation weyl F p hF hcovariance n0 hn0 x⟩

end Feit.E8FiveOriginalTorusFormsR56
