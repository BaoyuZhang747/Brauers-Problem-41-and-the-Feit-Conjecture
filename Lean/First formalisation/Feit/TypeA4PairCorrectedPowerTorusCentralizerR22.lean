import Feit.TypeA4PairTorusInnerCoefficientsR22
import Feit.TypeA4PairRootGeneratedFrobeniusPowersR22
import Feit.CyclicAutomorphismAmbient

/-! Centralizing powers of the SAME corrected matrix Frobenius, with the
actual positive word retained. If the left coordinate shifted by the inverse
word power lies in the literal torus, its coefficient Frobenius is trivial
and the left coordinate equals that word power. No word period, arbitrary
torus reduction, or original Carter-group identification is asserted. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairCorrectedPowerTorusCentralizerR22
open TypeA4PairGlueLatticeR20 TypeA4PairIntegralRootMatricesR21
open TypeA4PairRankOneFactorizationR21 TypeA4PairTorusMatricesR21
open TypeA4PairTorusGenerationR21 TypeA4PairRootGeneratedCoefficientsR21
open TypeA4PairRootGeneratedFrobeniusR21 TypeA4PairRootGeneratedFrobeniusPowersR22
open TypeA4PairTorusInnerCoefficientsR22 CyclicAutomorphismAmbient
open MatrixGraphFrobeniusR3

attribute [local instance] rootFintype

variable (k : Type*) [Field k] (p : ℕ) [ExpChar k p] [PerfectRing k p]

theorem corrected_power_of_centralizes_with_shifted_torus (n m : ℕ)
    (g : rootGenerated k)
    (hc : (⟨g, ⟨correctedRootFrobenius k p n ^ m,
        Subgroup.npow_mem_zpowers (correctedRootFrobenius k p n) m⟩⟩ :
        Ambient (correctedRootFrobenius k p n)) ∈
      Subgroup.centralizer (normal (correctedRootFrobenius k p n) : Set _))
    (ht : ∃ t : glued →+ Additive kˣ,
      (g * (positiveLiftInRootGroup k ^ (n * m))⁻¹ : (Matrix Index Index k)ˣ) =
        torusUnit k t) :
    iterateFrobeniusEquiv k p m = RingEquiv.refl k ∧
      g = positiveLiftInRootGroup k ^ (n * m) := by
  let q := positiveLiftInRootGroup k ^ (n * m)
  let h := g * q⁻¹
  obtain ⟨t, ht⟩ := ht
  have hcomm (u : rootGenerated k) :
      u * g = g * (q⁻¹ * coefficientAut k (iterateFrobeniusEquiv k p m) u * q) := by
    have hu : SemidirectProduct.inl u ∈ normal (correctedRootFrobenius k p n) := by
      change (SemidirectProduct.inl u : Ambient (correctedRootFrobenius k p n)).right = 1
      rfl
    have he := congrArg SemidirectProduct.left
      ((Subgroup.mem_centralizer_iff.mp hc) (SemidirectProduct.inl u) hu)
    have he' : u * g = g * (correctedRootFrobenius k p n ^ m) u := by
      simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply,
        Subgroup.subtype_apply] using he
    rw [correctedRootFrobenius_pow_apply] at he'
    exact he'
  have hshift (u : rootGenerated k) :
      u * h = h * coefficientAut k (iterateFrobeniusEquiv k p m) u := by
    have he := congrArg (fun v => v * q⁻¹) (hcomm u)
    simpa only [h, mul_assoc, mul_inv_cancel, mul_one] using he
  have hinner : coefficientAut k (iterateFrobeniusEquiv k p m) = MulAut.conj h⁻¹ := by
    apply MulEquiv.ext
    intro u
    rw [MulAut.conj_apply, inv_inv]
    calc
      coefficientAut k (iterateFrobeniusEquiv k p m) u =
          h⁻¹ * (h * coefficientAut k (iterateFrobeniusEquiv k p m) u) :=
        (inv_mul_cancel_left h _).symm
      _ = h⁻¹ * (u * h) := congrArg (fun v => h⁻¹ * v) (hshift u).symm
      _ = h⁻¹ * u * h := (mul_assoc _ _ _).symm
  have hT : (⟨torusUnit k (-t), torusUnit_mem k (-t)⟩ : rootGenerated k) = h⁻¹ := by
    apply Subtype.ext
    change torusUnit k (-t) = (g * q⁻¹ : (Matrix Index Index k)ˣ)⁻¹
    rw [ht, torusUnit_neg]
  have hrigid := eq_refl_and_torusUnit_eq_one_of_inner
    k (iterateFrobeniusEquiv k p m) (-t) (by rw [hT]; exact hinner)
  have hh : h = 1 := by
    apply inv_eq_one.mp
    rw [← hT]
    apply Subtype.ext
    exact hrigid.2
  exact ⟨hrigid.1, mul_inv_eq_one.mp hh⟩

theorem exists_corrected_power_of_centralizes [Finite k] (n : ℕ)
    (c : Ambient (correctedRootFrobenius k p n))
    (hc : c ∈ Subgroup.centralizer (normal (correctedRootFrobenius k p n) : Set _)) :
    ∃ m : ℕ, correctedRootFrobenius k p n ^ m = c.right.val ∧
      ((∃ t : glued →+ Additive kˣ,
        (c.left * (positiveLiftInRootGroup k ^ (n * m))⁻¹ :
          (Matrix Index Index k)ˣ) = torusUnit k t) →
        iterateFrobeniusEquiv k p m = RingEquiv.refl k ∧
          c.left = positiveLiftInRootGroup k ^ (n * m)) := by
  have hmemb : c.right.val ∈ Submonoid.powers (correctedRootFrobenius k p n) :=
    mem_powers_iff_mem_zpowers.mpr c.right.property
  obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).mp hmemb
  refine ⟨m, hm, ?_⟩
  intro ht
  have he : (⟨c.left, ⟨correctedRootFrobenius k p n ^ m,
      Subgroup.npow_mem_zpowers (correctedRootFrobenius k p n) m⟩⟩ :
      Ambient (correctedRootFrobenius k p n)) = c := by
    apply SemidirectProduct.ext
    · rfl
    · exact Subtype.ext hm
  exact corrected_power_of_centralizes_with_shifted_torus k p n m c.left
    (by rw [he]; exact hc) ht

end Feit.TypeA4PairCorrectedPowerTorusCentralizerR22
