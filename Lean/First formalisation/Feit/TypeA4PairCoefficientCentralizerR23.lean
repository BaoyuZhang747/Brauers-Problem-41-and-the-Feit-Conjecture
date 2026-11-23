import Feit.TypeA4PairCharTwoInnerCoefficientsR23
import Feit.TypeA4PairOddCentralizerNormalCenterR23

/-! Coefficient-inner rigidity in every characteristic, followed by the
actual centralizer of the SAME corrected matrix ambient. The primitive fifth
unit and residue-order assumptions remain explicit; neither a torus-left
condition nor a characteristic restriction is imposed. The surviving center
is not asserted trivial, and no original Carter comparison is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairCoefficientCentralizerR23
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairRootGeneratedCoefficientsR21 TypeA4PairRootGeneratedFrobeniusR21
open TypeA4PairRootGeneratedFrobeniusPowersR22 TypeA4PairCorrectedCentralizerArithmeticR23
open CyclicAutomorphismAmbient

attribute [local instance] rootFintype

variable (k : Type*) [Field k]

theorem eq_refl_of_inner (σ : k ≃+* k) (g : rootGenerated k)
    (hinner : coefficientAut k σ = MulAut.conj g) : σ = RingEquiv.refl k := by
  by_cases htwo : (2 : k) = 0
  · letI : CharP k 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero htwo
    exact TypeA4PairCharTwoInnerCoefficientsR23.eq_refl_of_inner k σ g hinner
  · exact TypeA4PairOddInnerCoefficientsR23.eq_refl_of_inner k htwo σ g hinner

variable (p : ℕ) [ExpChar k p] [PerfectRing k p]

theorem coefficient_period_of_centralizes (n m : ℕ) (g : rootGenerated k)
    (hc : (⟨g, ⟨correctedRootFrobenius k p n ^ m,
        Subgroup.npow_mem_zpowers (correctedRootFrobenius k p n) m⟩⟩ :
        Ambient (correctedRootFrobenius k p n)) ∈
      Subgroup.centralizer (normal (correctedRootFrobenius k p n) : Set _)) :
    iterateFrobeniusEquiv k p m = RingEquiv.refl k := by
  let q := positiveLiftInRootGroup k ^ (n * m)
  let h := g * q⁻¹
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
  exact eq_refl_of_inner k _ h⁻¹ hinner

theorem centralizer_right_eq_one [Finite k]
    {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5) (hp : orderOf (p : ZMod 5) = 4) (n : ℕ)
    (c : Ambient (correctedRootFrobenius k p n))
    (hc : c ∈ Subgroup.centralizer (normal (correctedRootFrobenius k p n) : Set _)) :
    c.right = 1 := by
  have hmemb : c.right.val ∈ Submonoid.powers (correctedRootFrobenius k p n) :=
    mem_powers_iff_mem_zpowers.mpr c.right.property
  obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).mp hmemb
  have he : (⟨c.left, ⟨correctedRootFrobenius k p n ^ m,
      Subgroup.npow_mem_zpowers (correctedRootFrobenius k p n) m⟩⟩ :
      Ambient (correctedRootFrobenius k p n)) = c := by
    apply SemidirectProduct.ext
    · rfl
    · exact Subtype.ext hm
  have hF := coefficient_period_of_centralizes k p n m c.left (by rw [he]; exact hc)
  have hfour := four_dvd_of_coefficient_period k p hζ hp m hF
  have hq : positiveLiftInRootGroup k ^ (n * m) = 1 := by
    obtain ⟨r, hr⟩ := hfour
    rw [hr]
    have hexp : n * (4 * r) = 4 * (n * r) := by ring
    rw [hexp, pow_mul, TypeA4PairOddCentralizerNormalCenterR23.positiveLiftInRootGroup_pow_four,
      one_pow]
  apply Subtype.ext
  rw [← hm]
  apply MulEquiv.ext
  intro u
  change (correctedRootFrobenius k p n ^ m) u = u
  rw [correctedRootFrobenius_pow_apply, hF, ← iterateFrobeniusEquiv_zero k p,
    coefficientFrobenius_zero, hq, inv_one, one_mul, mul_one]

theorem centralizer_eq_normal_center [Finite k]
    {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5) (hp : orderOf (p : ZMod 5) = 4) (n : ℕ) :
    Subgroup.centralizer (normal (correctedRootFrobenius k p n) : Set _) =
      (Subgroup.center (rootGenerated k)).map
        (SemidirectProduct.inl : rootGenerated k →* Ambient (correctedRootFrobenius k p n)) := by
  apply le_antisymm
  · intro c hc
    have hr := centralizer_right_eq_one k p hζ hp n c hc
    have hg : c.left ∈ Subgroup.center (rootGenerated k) := by
      apply Subgroup.mem_center_iff.mpr
      intro u
      have hu : SemidirectProduct.inl u ∈ normal (correctedRootFrobenius k p n) := by
        change (SemidirectProduct.inl u : Ambient (correctedRootFrobenius k p n)).right = 1
        rfl
      have he := congrArg SemidirectProduct.left
        ((Subgroup.mem_centralizer_iff.mp hc) (SemidirectProduct.inl u) hu)
      simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, hr, map_one, MulAut.one_apply] using he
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

end Feit.TypeA4PairCoefficientCentralizerR23
