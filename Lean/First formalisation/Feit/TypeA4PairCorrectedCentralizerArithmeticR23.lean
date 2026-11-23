import Feit.TypeA4PairCorrectedPowerCentralizerConverseR23

/-! On the SAME primitive fifth-root matrix-point branch, a coefficient
Frobenius period is divisible by four. The actual eighth-power identity for
the SAME positive-lift word then makes every centralizing element on the
explicit shifted-torus branch square to one. No fourth-power identity,
arbitrary-left classification, or original Carter identification is used. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairCorrectedCentralizerArithmeticR23
open TypeA4PairGlueLatticeR20 TypeA4PairIntegralRootMatricesR21
open TypeA4PairRankOneFactorizationR21 TypeA4PairTorusMatricesR21
open TypeA4PairRootGeneratedCoefficientsR21 TypeA4PairRootGeneratedFrobeniusR21
open TypeA4PairRootGeneratedFrobeniusPowersR22 TypeA4PairEighthCoefficientBoundR22
open TypeA4PairCorrectedPowerCentralizerConverseR23 CyclicAutomorphismAmbient

attribute [local instance] rootFintype

variable (k : Type*) [Field k] (p : ℕ) [ExpChar k p] [PerfectRing k p]

theorem four_dvd_of_coefficient_period {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5)
    (hp : orderOf (p : ZMod 5) = 4) (m : ℕ)
    (hF : iterateFrobeniusEquiv k p m = RingEquiv.refl k) : 4 ∣ m := by
  have hzpow : ζ ^ (p ^ m) = ζ ^ 1 := by
    apply Units.ext
    change (ζ : k) ^ (p ^ m) = (ζ : k) ^ 1
    have hvalue := congrArg (fun σ : k ≃+* k => σ (ζ : k)) hF
    simpa only [iterateFrobeniusEquiv_def, RingEquiv.refl_apply, pow_one] using hvalue
  have hmod : p ^ m ≡ 1 [MOD 5] := by
    have h := (hζ.isOfFinOrder (by decide)).pow_eq_pow_iff_modEq.mp hzpow
    simpa only [← hζ.eq_orderOf] using h
  have hpow : (p : ZMod 5) ^ m = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff (p ^ m) 1 5).mpr hmod
  simpa only [hp] using orderOf_dvd_of_pow_eq_one hpow

theorem centralizing_power_square {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5)
    (hp : orderOf (p : ZMod 5) = 4) (n m : ℕ) (g : rootGenerated k)
    (hc : (⟨g, ⟨correctedRootFrobenius k p n ^ m,
        Subgroup.npow_mem_zpowers (correctedRootFrobenius k p n) m⟩⟩ :
        Ambient (correctedRootFrobenius k p n)) ∈
      Subgroup.centralizer (normal (correctedRootFrobenius k p n) : Set _))
    (ht : ∃ t : glued →+ Additive kˣ,
      (g * (positiveLiftInRootGroup k ^ (n * m))⁻¹ : (Matrix Index Index k)ˣ) =
        torusUnit k t) :
    4 ∣ m ∧
      (⟨g, ⟨correctedRootFrobenius k p n ^ m,
        Subgroup.npow_mem_zpowers (correctedRootFrobenius k p n) m⟩⟩ :
        Ambient (correctedRootFrobenius k p n)) ^ 2 = 1 := by
  obtain ⟨hF, rfl⟩ := (centralizes_iff_with_shifted_torus k p n m g ht).mp hc
  have hfour := four_dvd_of_coefficient_period k p hζ hp m hF
  refine ⟨hfour, ?_⟩
  let q := positiveLiftInRootGroup k ^ (n * m)
  let a : Subgroup.zpowers (correctedRootFrobenius k p n) :=
    ⟨correctedRootFrobenius k p n ^ m,
      Subgroup.npow_mem_zpowers (correctedRootFrobenius k p n) m⟩
  let c : Ambient (correctedRootFrobenius k p n) := ⟨q, a⟩
  change c ^ 2 = 1
  have hinner : a.val = MulAut.conj q⁻¹ := by
    apply MulEquiv.ext
    intro u
    change (correctedRootFrobenius k p n ^ m) u = MulAut.conj q⁻¹ u
    rw [correctedRootFrobenius_pow_apply, hF, ← iterateFrobeniusEquiv_zero k p,
      coefficientFrobenius_zero]
    simp only [MulAut.conj_apply, inv_inv, q]
  have hq : q ^ 2 = 1 := by
    obtain ⟨r, hr⟩ := hfour
    change (positiveLiftInRootGroup k ^ (n * m)) ^ 2 = 1
    rw [← pow_mul, hr]
    have hexp : n * (4 * r) * 2 = 8 * (n * r) := by ring
    rw [hexp, pow_mul, positiveLiftInRootGroup_pow_eight, one_pow]
  have ha : a ^ 2 = 1 := by
    apply Subtype.ext
    change a.val ^ 2 = 1
    rw [hinner, ← map_pow, inv_pow, hq, inv_one, map_one]
  have hfix : a.val q = q := by
    rw [hinner, MulAut.conj_apply, inv_inv, inv_mul_cancel, one_mul]
  apply SemidirectProduct.ext
  · change (c ^ 2).left = 1
    rw [pow_two]
    change q * a.val q = 1
    rw [hfix, ← pow_two, hq]
  · exact (map_pow (SemidirectProduct.rightHom :
      Ambient (correctedRootFrobenius k p n) →*
        Subgroup.zpowers (correctedRootFrobenius k p n)) c 2).trans ha

theorem exists_fixed_point_with_centralizer_square {ζ : kˣ}
    (hζ : IsPrimitiveRoot ζ 5) (hp : orderOf (p : ZMod 5) = 4) :
    ∃ n : ℕ, (n = 1 ∨ n = 3) ∧
      correctedRootFrobenius k p n (matrixPointInRootGroup k hζ) =
        matrixPointInRootGroup k hζ ∧
      ∀ (m : ℕ) (g : rootGenerated k),
        (⟨g, ⟨correctedRootFrobenius k p n ^ m,
          Subgroup.npow_mem_zpowers (correctedRootFrobenius k p n) m⟩⟩ :
          Ambient (correctedRootFrobenius k p n)) ∈
          Subgroup.centralizer (normal (correctedRootFrobenius k p n) : Set _) →
        (∃ t : glued →+ Additive kˣ,
          (g * (positiveLiftInRootGroup k ^ (n * m))⁻¹ : (Matrix Index Index k)ˣ) =
            torusUnit k t) →
        4 ∣ m ∧
          (⟨g, ⟨correctedRootFrobenius k p n ^ m,
            Subgroup.npow_mem_zpowers (correctedRootFrobenius k p n) m⟩⟩ :
            Ambient (correctedRootFrobenius k p n)) ^ 2 = 1 := by
  obtain ⟨n, hn, _, hfixed⟩ := exists_correctedRootFrobenius_fixed k p hζ hp
  exact ⟨n, hn, hfixed, fun m g hc ht => centralizing_power_square k p hζ hp n m g hc ht⟩

end Feit.TypeA4PairCorrectedCentralizerArithmeticR23
