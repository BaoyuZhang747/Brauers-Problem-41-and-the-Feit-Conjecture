import Feit.TypeA4PairOddCentralizerResidualR23
import Feit.TypeA4PairPositiveFourthCertificateR22

/-! The actual fourth-power certificate removes the corrected cyclic
coordinate from every centralizer element in the odd branch with the SAME
primitive fifth unit and order-four residue. The remaining subgroup is
exactly the embedded center of the SAME rootGenerated group. The center is
not asserted trivial, and no original Carter comparison is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairOddCentralizerNormalCenterR23
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairRootGeneratedFrobeniusR21 TypeA4PairRootGeneratedFrobeniusPowersR22
open TypeA4PairCorrectedCentralizerArithmeticR23 TypeA4PairOddCentralizerResidualR23
open TypeA4PairPositiveFourthCertificateR22 CyclicAutomorphismAmbient

attribute [local instance] rootFintype

theorem positiveLiftInRootGroup_pow_four (k : Type*) [CommRing k] :
    positiveLiftInRootGroup k ^ 4 = 1 := by
  apply Subtype.ext
  exact positiveLiftUnit_pow_four k

variable (k : Type*) [Field k] [Finite k]
variable (p : ℕ) [ExpChar k p] [PerfectRing k p]

theorem centralizer_eq_normal_center (htwo : (2 : k) ≠ 0)
    {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5) (hp : orderOf (p : ZMod 5) = 4) (n : ℕ) :
    Subgroup.centralizer (normal (correctedRootFrobenius k p n) : Set _) =
      (Subgroup.center (rootGenerated k)).map
        (SemidirectProduct.inl : rootGenerated k →* Ambient (correctedRootFrobenius k p n)) := by
  apply le_antisymm
  · intro c hc
    obtain ⟨m, hm, hF, hz⟩ := exists_period_and_center k p htwo n c hc
    have hfour := four_dvd_of_coefficient_period k p hζ hp m hF
    have hq : positiveLiftInRootGroup k ^ (n * m) = 1 := by
      obtain ⟨r, hr⟩ := hfour
      rw [hr]
      have hexp : n * (4 * r) = 4 * (n * r) := by ring
      rw [hexp, pow_mul, positiveLiftInRootGroup_pow_four, one_pow]
    have hr : c.right = 1 := by
      apply Subtype.ext
      rw [← hm]
      apply MulEquiv.ext
      intro u
      change (correctedRootFrobenius k p n ^ m) u = u
      rw [correctedRootFrobenius_pow_apply, hF, ← iterateFrobeniusEquiv_zero k p,
        coefficientFrobenius_zero, hq, inv_one, one_mul, mul_one]
    have hg : c.left ∈ Subgroup.center (rootGenerated k) := by
      simpa only [hq, inv_one, mul_one] using hz
    refine Subgroup.mem_map.mpr ⟨c.left, hg, ?_⟩
    apply SemidirectProduct.ext
    · rfl
    · exact hr.symm
  · rintro c ⟨g, hg, rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    intro a ha
    have hr : a.right = 1 := ha
    apply SemidirectProduct.ext
    · change a.left * (Subgroup.zpowers (correctedRootFrobenius k p n)).subtype a.right g =
        g * (1 : MulAut (rootGenerated k)) a.left
      rw [hr]
      simpa only [map_one, MulAut.one_apply] using Subgroup.mem_center_iff.mp hg a.left
    · change a.right * 1 = 1 * a.right
      rw [mul_one, one_mul]

theorem centralizer_right_eq_one (htwo : (2 : k) ≠ 0)
    {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5) (hp : orderOf (p : ZMod 5) = 4) (n : ℕ)
    (c : Ambient (correctedRootFrobenius k p n))
    (hc : c ∈ Subgroup.centralizer (normal (correctedRootFrobenius k p n) : Set _)) :
    c.right = 1 := by
  rw [centralizer_eq_normal_center k p htwo hζ hp n] at hc
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hc
  rfl

end Feit.TypeA4PairOddCentralizerNormalCenterR23
