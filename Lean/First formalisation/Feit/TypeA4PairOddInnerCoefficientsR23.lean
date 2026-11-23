import Feit.TypeA4PairCorrectedCentralizerArithmeticR23

/-! In odd characteristic, the literal simple-root polynomial at parameters
one and minus one determines its linear coefficient. Conjugation implementing
a coefficient automorphism fixes those two units, hence every parameter of
the SAME root group, and the field automorphism is trivial. The corrected
ambient consequence needs no shifted-torus assumption. It leaves the residual
central implementer and the original Carter/action identification open. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairOddInnerCoefficientsR23
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairRankOneFactorizationR21 TypeA4PairRootCoefficientActionR21
open TypeA4PairRootGeneratedCoefficientsR21 TypeA4PairRootGeneratedFrobeniusR21
open TypeA4PairRootGeneratedFrobeniusPowersR22 TypeA4PairCorrectedCentralizerArithmeticR23
open CyclicAutomorphismAmbient MatrixGraphFrobeniusR3

attribute [local instance] rootFintype

variable (k : Type*) [Field k]

theorem eq_refl_of_inner (htwo : (2 : k) ≠ 0) (σ : k ≃+* k)
    (g : rootGenerated k) (hinner : coefficientAut k σ = MulAut.conj g) :
    σ = RingEquiv.refl k := by
  let A : Matrix Index Index k := (g : (Matrix Index Index k)ˣ).val
  have hvalue (a : k) :
      rootHom k 0 (Multiplicative.ofAdd (σ a)) =
        (g : (Matrix Index Index k)ˣ) * rootHom k 0 (Multiplicative.ofAdd a) *
          (g : (Matrix Index Index k)ˣ)⁻¹ := by
    have h := congrArg (fun f : MulAut (rootGenerated k) =>
      (f ⟨rootHom k 0 (Multiplicative.ofAdd a), rootHom_mem k 0 a⟩ :
        (Matrix Index Index k)ˣ)) hinner
    change coefficients σ (rootHom k 0 (Multiplicative.ofAdd a)) = _ at h
    rw [coefficients_rootHom] at h
    exact h
  have hfixed (a : k) (ha : σ a = a) :
      Commute A (rootHom k 0 (Multiplicative.ofAdd a)).val := by
    have h := hvalue a
    rw [ha] at h
    have hu : (g : (Matrix Index Index k)ˣ) * rootHom k 0 (Multiplicative.ofAdd a) =
        rootHom k 0 (Multiplicative.ofAdd a) * (g : (Matrix Index Index k)ˣ) :=
      (mul_inv_eq_iff_eq_mul).mp h.symm
    exact congrArg Units.val hu
  have hplus := hfixed 1 (map_one σ)
  have hminus := hfixed (-1) (by rw [map_neg, map_one])
  have hdifference : (rootHom k 0 (Multiplicative.ofAdd (1 : k))).val -
      (rootHom k 0 (Multiplicative.ofAdd (-1 : k))).val =
        (2 : k) • raisingK k 0 := by
    rw [rootHom_val, rootHom_val]
    simp only [one_pow, neg_one_sq, one_smul, neg_one_smul, two_smul]
    abel
  have hE2 : Commute A ((2 : k) • raisingK k 0) := by
    rw [← hdifference]
    exact hplus.sub_right hminus
  have hE : Commute A (raisingK k 0) := by
    have h := hE2.smul_right ((2 : k)⁻¹)
    simpa only [smul_smul, inv_mul_cancel₀ htwo, one_smul] using h
  have hD2 : Commute A ((2 : k) • dividedSquareK k 0) := by
    simpa only [pow_two, raisingK_square] using hE.pow_right 2
  have hD : Commute A (dividedSquareK k 0) := by
    have h := hD2.smul_right ((2 : k)⁻¹)
    simpa only [smul_smul, inv_mul_cancel₀ htwo, one_smul] using h
  have hall (a : k) : Commute A (rootHom k 0 (Multiplicative.ofAdd a)).val := by
    rw [rootHom_val]
    exact ((Commute.one_right A).add_right (hE.smul_right a)).add_right
      (hD.smul_right (a ^ 2))
  apply RingEquiv.ext
  intro a
  have hu : (g : (Matrix Index Index k)ˣ) * rootHom k 0 (Multiplicative.ofAdd a) =
      rootHom k 0 (Multiplicative.ofAdd a) * (g : (Matrix Index Index k)ˣ) := by
    apply Units.ext
    exact (hall a).eq
  have he : rootHom k 0 (Multiplicative.ofAdd (σ a)) =
      rootHom k 0 (Multiplicative.ofAdd a) := by
    rw [hvalue, hu, mul_assoc, mul_inv_cancel, mul_one]
  exact congrArg Multiplicative.toAdd (rootHom_injective k 0 he)

variable (p : ℕ) [ExpChar k p] [PerfectRing k p]

theorem coefficient_period_of_centralizes (htwo : (2 : k) ≠ 0)
    (n m : ℕ) (g : rootGenerated k)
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
  exact eq_refl_of_inner k htwo _ h⁻¹ hinner

theorem four_dvd_of_centralizes (htwo : (2 : k) ≠ 0)
    {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5) (hp : orderOf (p : ZMod 5) = 4)
    (n m : ℕ) (g : rootGenerated k)
    (hc : (⟨g, ⟨correctedRootFrobenius k p n ^ m,
        Subgroup.npow_mem_zpowers (correctedRootFrobenius k p n) m⟩⟩ :
        Ambient (correctedRootFrobenius k p n)) ∈
      Subgroup.centralizer (normal (correctedRootFrobenius k p n) : Set _)) : 4 ∣ m :=
  four_dvd_of_coefficient_period k p hζ hp m
    (coefficient_period_of_centralizes k p htwo n m g hc)

end Feit.TypeA4PairOddInnerCoefficientsR23
