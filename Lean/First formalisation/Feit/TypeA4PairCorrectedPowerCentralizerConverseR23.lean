import Feit.TypeA4PairCorrectedPowerTorusCentralizerR22
import Feit.TypeA4PairEighthCoefficientBoundR22

/-! The converse and an actual exponent bound for the SAME corrected matrix
ambient. The compensating positive-word power is retained literally. On the
explicit shifted-torus branch, centralization is equivalent to a coefficient
period and the prescribed left coordinate. The existing full-matrix eighth
power theorem then bounds this actual ambient element. No arbitrary-left
classification, fourth-power identity, or original Carter identification is used. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairCorrectedPowerCentralizerConverseR23
open TypeA4PairGlueLatticeR20 TypeA4PairIntegralRootMatricesR21
open TypeA4PairRankOneFactorizationR21 TypeA4PairTorusMatricesR21
open TypeA4PairRootGeneratedCoefficientsR21 TypeA4PairRootGeneratedFrobeniusR21
open TypeA4PairRootGeneratedFrobeniusPowersR22
open TypeA4PairCorrectedPowerTorusCentralizerR22 TypeA4PairEighthCoefficientBoundR22
open CyclicAutomorphismAmbient

attribute [local instance] rootFintype

variable (k : Type*) [Field k] (p : ℕ) [ExpChar k p] [PerfectRing k p]

theorem centralizes_of_coefficient_period (n m : ℕ)
    (hF : iterateFrobeniusEquiv k p m = RingEquiv.refl k) :
    (⟨positiveLiftInRootGroup k ^ (n * m),
      ⟨correctedRootFrobenius k p n ^ m,
        Subgroup.npow_mem_zpowers (correctedRootFrobenius k p n) m⟩⟩ :
      Ambient (correctedRootFrobenius k p n)) ∈
        Subgroup.centralizer (normal (correctedRootFrobenius k p n) : Set _) := by
  apply Subgroup.mem_centralizer_iff.mpr
  intro a ha
  have hr : a.right = 1 := ha
  apply SemidirectProduct.ext
  · change a.left * (Subgroup.zpowers (correctedRootFrobenius k p n)).subtype a.right
        (positiveLiftInRootGroup k ^ (n * m)) =
      positiveLiftInRootGroup k ^ (n * m) *
        (correctedRootFrobenius k p n ^ m) a.left
    rw [hr]
    simp only [map_one, MulAut.one_apply]
    rw [correctedRootFrobenius_pow_apply, hF, ← iterateFrobeniusEquiv_zero k p,
      coefficientFrobenius_zero]
    group
  · change a.right * _ = _ * a.right
    rw [hr, one_mul, mul_one]

theorem centralizes_iff_with_shifted_torus (n m : ℕ) (g : rootGenerated k)
    (ht : ∃ t : glued →+ Additive kˣ,
      (g * (positiveLiftInRootGroup k ^ (n * m))⁻¹ : (Matrix Index Index k)ˣ) =
        torusUnit k t) :
    ((⟨g, ⟨correctedRootFrobenius k p n ^ m,
        Subgroup.npow_mem_zpowers (correctedRootFrobenius k p n) m⟩⟩ :
        Ambient (correctedRootFrobenius k p n)) ∈
      Subgroup.centralizer (normal (correctedRootFrobenius k p n) : Set _)) ↔
      iterateFrobeniusEquiv k p m = RingEquiv.refl k ∧
        g = positiveLiftInRootGroup k ^ (n * m) := by
  constructor
  · intro hc
    exact corrected_power_of_centralizes_with_shifted_torus k p n m g hc ht
  · rintro ⟨hF, rfl⟩
    exact centralizes_of_coefficient_period k p n m hF

theorem centralizing_power_eighth (n m : ℕ) (g : rootGenerated k)
    (hc : (⟨g, ⟨correctedRootFrobenius k p n ^ m,
        Subgroup.npow_mem_zpowers (correctedRootFrobenius k p n) m⟩⟩ :
        Ambient (correctedRootFrobenius k p n)) ∈
      Subgroup.centralizer (normal (correctedRootFrobenius k p n) : Set _))
    (ht : ∃ t : glued →+ Additive kˣ,
      (g * (positiveLiftInRootGroup k ^ (n * m))⁻¹ : (Matrix Index Index k)ˣ) =
        torusUnit k t) :
    (⟨g, ⟨correctedRootFrobenius k p n ^ m,
        Subgroup.npow_mem_zpowers (correctedRootFrobenius k p n) m⟩⟩ :
        Ambient (correctedRootFrobenius k p n)) ^ 8 = 1 := by
  obtain ⟨hF, rfl⟩ :=
    corrected_power_of_centralizes_with_shifted_torus k p n m g hc ht
  let q := positiveLiftInRootGroup k ^ (n * m)
  let a : Subgroup.zpowers (correctedRootFrobenius k p n) :=
    ⟨correctedRootFrobenius k p n ^ m,
      Subgroup.npow_mem_zpowers (correctedRootFrobenius k p n) m⟩
  let c : Ambient (correctedRootFrobenius k p n) := ⟨q, a⟩
  change c ^ 8 = 1
  have hinner : a.val = MulAut.conj q⁻¹ := by
    apply MulEquiv.ext
    intro u
    change (correctedRootFrobenius k p n ^ m) u = MulAut.conj q⁻¹ u
    rw [correctedRootFrobenius_pow_apply, hF, ← iterateFrobeniusEquiv_zero k p,
      coefficientFrobenius_zero]
    simpa only [MulAut.conj_apply, inv_inv, q]
  have hq : q ^ 8 = 1 := by
    change (positiveLiftInRootGroup k ^ (n * m)) ^ 8 = 1
    rw [← pow_mul, Nat.mul_comm (n * m) 8, pow_mul,
      positiveLiftInRootGroup_pow_eight, one_pow]
  have ha : a ^ 8 = 1 := by
    apply Subtype.ext
    change a.val ^ 8 = 1
    rw [hinner, ← map_pow, inv_pow, hq, inv_one, map_one]
  have hfix : a.val q = q := by
    rw [hinner, MulAut.conj_apply, inv_inv, inv_mul_cancel, one_mul]
  have hleft (r : ℕ) : (c ^ r).left = q ^ r := by
    induction r with
    | zero => rfl
    | succ r ih =>
        calc
          (c ^ (r + 1)).left = (c * c ^ r).left :=
            congrArg SemidirectProduct.left (pow_succ' c r)
          _ = q * a.val ((c ^ r).left) := rfl
          _ = q * a.val (q ^ r) := congrArg (fun u => q * a.val u) ih
          _ = q * q ^ r := by rw [map_pow, hfix]
          _ = q ^ (r + 1) := (pow_succ' q r).symm
  apply SemidirectProduct.ext
  · exact (hleft 8).trans hq
  · exact (map_pow (SemidirectProduct.rightHom :
      Ambient (correctedRootFrobenius k p n) →*
        Subgroup.zpowers (correctedRootFrobenius k p n)) c 8).trans ha

end Feit.TypeA4PairCorrectedPowerCentralizerConverseR23
