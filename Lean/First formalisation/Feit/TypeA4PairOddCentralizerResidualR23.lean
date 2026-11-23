import Feit.TypeA4PairOddInnerCoefficientsR23
import Mathlib.GroupTheory.Subgroup.Center

/-! Exact residual-center classification for the SAME corrected matrix
ambient in odd characteristic. The field period is derived from actual
centralization, and the remaining left factor is proved central. This does
not assert that the residual factor is trivial or identify an original
Carter group with the constructed matrix carrier. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairOddCentralizerResidualR23
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairRootGeneratedCoefficientsR21 TypeA4PairRootGeneratedFrobeniusR21
open TypeA4PairRootGeneratedFrobeniusPowersR22 TypeA4PairOddInnerCoefficientsR23
open CyclicAutomorphismAmbient

attribute [local instance] rootFintype

variable (k : Type*) [Field k] (p : ℕ) [ExpChar k p] [PerfectRing k p]

theorem centralizes_iff_period_and_center (htwo : (2 : k) ≠ 0)
    (n m : ℕ) (g : rootGenerated k) :
    ((⟨g, ⟨correctedRootFrobenius k p n ^ m,
        Subgroup.npow_mem_zpowers (correctedRootFrobenius k p n) m⟩⟩ :
        Ambient (correctedRootFrobenius k p n)) ∈
      Subgroup.centralizer (normal (correctedRootFrobenius k p n) : Set _)) ↔
      iterateFrobeniusEquiv k p m = RingEquiv.refl k ∧
        g * (positiveLiftInRootGroup k ^ (n * m))⁻¹ ∈
          Subgroup.center (rootGenerated k) := by
  let q := positiveLiftInRootGroup k ^ (n * m)
  constructor
  · intro hc
    have hF := coefficient_period_of_centralizes k p htwo n m g hc
    refine ⟨hF, Subgroup.mem_center_iff.mpr ?_⟩
    intro u
    have hu : SemidirectProduct.inl u ∈ normal (correctedRootFrobenius k p n) := by
      change (SemidirectProduct.inl u : Ambient (correctedRootFrobenius k p n)).right = 1
      rfl
    have he := congrArg SemidirectProduct.left
      ((Subgroup.mem_centralizer_iff.mp hc) (SemidirectProduct.inl u) hu)
    have he' : u * g = g * (correctedRootFrobenius k p n ^ m) u := by
      simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply,
        Subgroup.subtype_apply] using he
    rw [correctedRootFrobenius_pow_apply, hF, ← iterateFrobeniusEquiv_zero k p,
      coefficientFrobenius_zero] at he'
    have hz := congrArg (fun v => v * q⁻¹) he'
    simpa only [q, mul_assoc, mul_inv_cancel, mul_one] using hz
  · rintro ⟨hF, hz⟩
    apply Subgroup.mem_centralizer_iff.mpr
    intro a ha
    have hr : a.right = 1 := ha
    apply SemidirectProduct.ext
    · change a.left * (Subgroup.zpowers (correctedRootFrobenius k p n)).subtype a.right g =
        g * (correctedRootFrobenius k p n ^ m) a.left
      rw [hr]
      simp only [map_one, MulAut.one_apply]
      rw [correctedRootFrobenius_pow_apply, hF, ← iterateFrobeniusEquiv_zero k p,
        coefficientFrobenius_zero]
      have he := congrArg (fun v => v * q) (Subgroup.mem_center_iff.mp hz a.left)
      simpa only [q, mul_assoc, inv_mul_cancel, mul_one] using he
    · change a.right * _ = _ * a.right
      rw [hr, one_mul, mul_one]

theorem exists_period_and_center [Finite k] (htwo : (2 : k) ≠ 0) (n : ℕ)
    (c : Ambient (correctedRootFrobenius k p n))
    (hc : c ∈ Subgroup.centralizer (normal (correctedRootFrobenius k p n) : Set _)) :
    ∃ m : ℕ, correctedRootFrobenius k p n ^ m = c.right.val ∧
      iterateFrobeniusEquiv k p m = RingEquiv.refl k ∧
      c.left * (positiveLiftInRootGroup k ^ (n * m))⁻¹ ∈
        Subgroup.center (rootGenerated k) := by
  have hmemb : c.right.val ∈ Submonoid.powers (correctedRootFrobenius k p n) :=
    mem_powers_iff_mem_zpowers.mpr c.right.property
  obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).mp hmemb
  refine ⟨m, hm, ?_⟩
  have he : (⟨c.left, ⟨correctedRootFrobenius k p n ^ m,
      Subgroup.npow_mem_zpowers (correctedRootFrobenius k p n) m⟩⟩ :
      Ambient (correctedRootFrobenius k p n)) = c := by
    apply SemidirectProduct.ext
    · rfl
    · exact Subtype.ext hm
  exact (centralizes_iff_period_and_center k p htwo n m c.left).mp
    (by rw [he]; exact hc)

end Feit.TypeA4PairOddCentralizerResidualR23
