import Feit.G2ProjectiveAutomorphismEmbeddingR27

/-! Native SL(2,8) centralizers and simultaneous transvection normalization.
No classification or original fixed-G2 recognition is assumed. -/

noncomputable section
namespace Feit.G2SL2AutomorphismNormalizationR27
open G2F8CoefficientActionR26 SL2BruhatCoordinatesR19

private theorem upper_mul (x y : F8) : upper x * upper y = upper (x + y) :=
  (Matrix.SpecialLinearGroup.transvection_add (show (0 : Fin 2) ≠ 1 by decide) x y).symm

private theorem upper_inv (x : F8) : (upper x)⁻¹ = upper x := by
  simpa only [upper, CharTwo.neg_eq] using
    Matrix.SpecialLinearGroup.transvection_inv (show (0 : Fin 2) ≠ 1 by decide) x

private theorem upper_sq (x : F8) : (upper x) ^ 2 = 1 := by
  rw [pow_two, upper_mul, CharTwo.add_self_eq_zero, upper_zero]

private theorem lower_sq (x : F8) : (lower x) ^ 2 = 1 := by
  rw [pow_two, lower, ← Matrix.SpecialLinearGroup.transvection_add
    (show (1 : Fin 2) ≠ 0 by decide), CharTwo.add_self_eq_zero]
  exact Matrix.SpecialLinearGroup.transvection_coeff_zero _

private theorem square_root (x : F8) : ∃ t : F8, t ^ 2 = x := by
  refine ⟨G2F8CoefficientActionR26.frobenius.symm x, ?_⟩
  rw [← frobenius_apply, AlgEquiv.apply_symm_apply]

private theorem involution_diagonal (g : SL) (hg : g ^ 2 = 1) :
    g 0 0 = g 1 1 := by
  have hi : g = g⁻¹ := mul_eq_one_iff_eq_inv.mp (by simpa only [pow_two] using hg)
  have h := congrArg (fun x : SL => (x : Matrix (Fin 2) (Fin 2) F8) 0 0) hi
  simpa only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using h

theorem commute_upper_iff (g : SL) :
    g * upper (1 : F8) = upper 1 * g ↔ g = upper (g 0 1) := by
  constructor
  · intro hu
    have hu00 : g 0 0 = g 0 0 + g 1 0 := by
      have h := congrArg (fun x : SL => (x : Matrix (Fin 2) (Fin 2) F8) 0 0) hu
      simpa [Matrix.SpecialLinearGroup.coe_mul, upper_coe, Matrix.mul_apply,
        Fin.sum_univ_two] using h
    have hc : g 1 0 = 0 :=
      add_left_cancel (show g 0 0 + g 1 0 = g 0 0 + 0 by simpa using hu00.symm)
    have hu01 : g 0 0 + g 0 1 = g 0 1 + g 1 1 := by
      have h := congrArg (fun x : SL => (x : Matrix (Fin 2) (Fin 2) F8) 0 1) hu
      simpa [Matrix.SpecialLinearGroup.coe_mul, upper_coe, Matrix.mul_apply,
        Fin.sum_univ_two] using h
    have hd : g 0 0 = g 1 1 :=
      add_right_cancel (show g 0 0 + g 0 1 = g 1 1 + g 0 1 by
        simpa only [add_comm] using hu01)
    have hs : (g 0 0) ^ 2 = 1 := by
      simpa only [Matrix.det_fin_two, hc, ← hd, mul_zero, sub_zero, pow_two]
        using g.property
    have ha : g 0 0 = 1 := CharTwo.sq_injective (hs.trans (one_pow 2).symm)
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper_coe, hc, ← hd, ha]
  · intro hg
    rw [hg, upper_mul, upper_mul, add_comm]

theorem commute_lower_iff (g : SL) :
    g * lower (1 : F8) = lower 1 * g ↔ g = lower (g 1 0) := by
  constructor
  · intro hl
    have hl00 : g 0 0 + g 0 1 = g 0 0 := by
      have h := congrArg (fun x : SL => (x : Matrix (Fin 2) (Fin 2) F8) 0 0) hl
      simpa [Matrix.SpecialLinearGroup.coe_mul, lower_coe, Matrix.mul_apply,
        Fin.sum_univ_two] using h
    have hb : g 0 1 = 0 :=
      add_left_cancel (show g 0 0 + g 0 1 = g 0 0 + 0 by simpa using hl00)
    have hl10 : g 1 0 + g 1 1 = g 0 0 + g 1 0 := by
      have h := congrArg (fun x : SL => (x : Matrix (Fin 2) (Fin 2) F8) 1 0) hl
      simpa [Matrix.SpecialLinearGroup.coe_mul, lower_coe, Matrix.mul_apply,
        Fin.sum_univ_two] using h
    have hd : g 1 1 = g 0 0 :=
      add_left_cancel (show g 1 0 + g 1 1 = g 1 0 + g 0 0 by
        simpa only [add_comm] using hl10)
    have hs : (g 0 0) ^ 2 = 1 := by
      simpa only [Matrix.det_fin_two, hb, hd, zero_mul, sub_zero, pow_two]
        using g.property
    have ha : g 0 0 = 1 := CharTwo.sq_injective (hs.trans (one_pow 2).symm)
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lower_coe, hb, hd, ha]
  · intro hg
    rw [hg]
    apply Subtype.ext
    simp [Matrix.SpecialLinearGroup.coe_mul, lower_coe, Matrix.mul_fin_two, add_comm]

theorem involution_conjugate_upper (g : SL) (hg : g ^ 2 = 1) (hne : g ≠ 1) :
    ∃ p : SL, p * g * p⁻¹ = upper (1 : F8) := by
  have hd := involution_diagonal g hg
  by_cases hc : g 1 0 = 0
  · have hs : (g 0 0) ^ 2 = 1 := by
      simpa only [Matrix.det_fin_two, hc, ← hd, mul_zero, sub_zero, pow_two]
        using g.property
    have ha : g 0 0 = 1 := CharTwo.sq_injective (hs.trans (one_pow 2).symm)
    have hu : g = upper (g 0 1) := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [upper_coe, hc, ← hd, ha]
    have hb : g 0 1 ≠ 0 := by
      intro h
      exact hne (hu.trans (by rw [h, upper_zero]))
    obtain ⟨t, ht⟩ := square_root (g 0 1)⁻¹
    have ht0 : t ≠ 0 := by
      intro h
      have : (g 0 1)⁻¹ = 0 := by simpa only [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] using ht.symm
      exact inv_ne_zero hb this
    refine ⟨diagonal t ht0, ?_⟩
    rw [hu, diagonal_upper_conjugate, ht, inv_mul_cancel₀ hb]
  · let a := g 0 0
    let b := g 0 1
    let c := g 1 0
    have hdet : a ^ 2 + b * c = 1 := by
      simpa only [Matrix.det_fin_two, ← hd, CharTwo.sub_eq_add, pow_two]
        using g.property
    obtain ⟨t, ht⟩ := square_root c⁻¹
    have hP : Matrix.det (!![t * (a + 1), t; t * c, 0] :
        Matrix (Fin 2) (Fin 2) F8) = 1 := by
      simp only [Matrix.det_fin_two_of, mul_zero, zero_sub, CharTwo.neg_eq]
      calc
        t * (t * c) = t ^ 2 * c := by ring
        _ = 1 := by rw [ht, inv_mul_cancel₀ hc]
    let P : SL := ⟨!![t * (a + 1), t; t * c, 0], hP⟩
    have hgp : g * P = P * upper (1 : F8) := by
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, upper_coe,
        Matrix.eta_fin_two (g : Matrix (Fin 2) (Fin 2) F8)]
      change !![a, b; c, g 1 1] * !![t * (a + 1), t; t * c, 0] =
        !![t * (a + 1), t; t * c, 0] * !![1, 1; 0, 1]
      rw [← hd, Matrix.mul_fin_two, Matrix.mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j
      · change a * (t * (a + 1)) + b * (t * c) = t * (a + 1) * 1 + t * 0
        calc
          _ = t * (a ^ 2 + b * c + a) := by ring
          _ = _ := by rw [hdet]; ring
      · simp [mul_add, add_assoc, CharTwo.add_self_eq_zero, mul_comm]
      · change c * (t * (a + 1)) + a * (t * c) = t * c * 1 + 0 * 0
        calc
          _ = t * c * (a + a + 1) := by ring
          _ = _ := by rw [CharTwo.add_self_eq_zero]; ring
      · simp [mul_comm]
    refine ⟨P⁻¹, ?_⟩
    simp only [inv_inv]
    calc
      P⁻¹ * g * P = P⁻¹ * (g * P) := mul_assoc _ _ _
      _ = P⁻¹ * (P * upper 1) := congrArg (fun x : SL => P⁻¹ * x) hgp
      _ = upper 1 := inv_mul_cancel_left _ _

private theorem upper_lower_braid :
    upper (1 : F8) * lower 1 * upper 1 = lower 1 * upper 1 * lower 1 := by
  apply Subtype.ext
  simp [Matrix.SpecialLinearGroup.coe_mul, upper_coe, lower_coe,
    Matrix.mul_fin_two, CharTwo.add_self_eq_zero]

private theorem upper_ne_lower : upper (1 : F8) ≠ lower 1 := by
  intro h
  have := congrArg (fun x : SL => (x : Matrix (Fin 2) (Fin 2) F8) 0 1) h
  simpa [upper_coe, lower_coe] using this

private theorem braid_partner (B : SL) (hB : B ^ 2 = 1)
    (hne : B ≠ upper (1 : F8))
    (hbraid : upper (1 : F8) * B * upper 1 = B * upper 1 * B) :
    ∃ t : F8, upper t * B * (upper t)⁻¹ = lower (1 : F8) := by
  let a := B 0 0
  let b := B 0 1
  let c := B 1 0
  have hd := involution_diagonal B hB
  have h10 := congrArg (fun x : SL => (x : Matrix (Fin 2) (Fin 2) F8) 1 0) hbraid
  have h01 := congrArg (fun x : SL => (x : Matrix (Fin 2) (Fin 2) F8) 0 1) hbraid
  simp [Matrix.SpecialLinearGroup.coe_mul, upper_coe, Matrix.mul_apply,
    Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two, ← hd] at h10 h01
  have hc2 : c = c ^ 2 := by
    calc
      c = c * a + (c + a) * c := h10
      _ = c ^ 2 + (c * a + c * a) := by ring
      _ = c ^ 2 := by rw [CharTwo.add_self_eq_zero, add_zero]
  have hbc : b + c = a ^ 2 := by
    calc
      b + c = a + c + (b + a) := by
        rw [show a + c + (b + a) = b + c + (a + a) by ring,
          CharTwo.add_self_eq_zero, add_zero]
      _ = a * b + (a + b) * a := h01
      _ = a ^ 2 + (a * b + a * b) := by ring
      _ = a ^ 2 := by rw [CharTwo.add_self_eq_zero, add_zero]
  have hc0 : c ≠ 0 := by
    intro hc
    have hcB : B 1 0 = 0 := hc
    have hs : a ^ 2 = 1 := by
      simpa only [Matrix.det_fin_two, ← hd, hcB, mul_zero, sub_zero, pow_two]
        using B.property
    have ha : a = 1 := CharTwo.sq_injective (hs.trans (one_pow 2).symm)
    have hb : b = 1 := by simpa only [hc, add_zero, ha, one_pow] using hbc
    apply hne
    apply Subtype.ext
    rw [upper_coe, Matrix.eta_fin_two (B : Matrix (Fin 2) (Fin 2) F8), ← hd]
    change !![a, b; c, a] = !![1, 1; 0, 1]
    rw [ha, hb, hc]
  have hc : c = 1 := mul_left_cancel₀ hc0 (by simpa only [pow_two, mul_one] using hc2.symm)
  have hb : b = a ^ 2 + 1 := by
    exact (CharTwo.add_eq_iff_eq_add.mp (by simpa only [hc] using hbc))
  refine ⟨a + 1, ?_⟩
  rw [upper_inv]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, upper_coe,
    lower_coe, Matrix.eta_fin_two (B : Matrix (Fin 2) (Fin 2) F8)]
  change !![1, a + 1; 0, 1] * !![a, b; c, B 1 1] * !![1, a + 1; 0, 1] = !![1, 0; 1, 1]
  rw [← hd, hc, hb, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [a, mul_add, add_mul, pow_two, add_assoc, add_comm, add_left_comm,
      CharTwo.add_self_eq_zero,
      CharTwo.add_cancel_left, CharTwo.add_cancel_right]

theorem exists_normalized_automorphism (α : MulAut SL) :
    ∃ p : SL, (MulAut.conj p * α) (upper (1 : F8)) = upper 1 ∧
      (MulAut.conj p * α) (lower (1 : F8)) = lower 1 := by
  have hu2 : (α (upper (1 : F8))) ^ 2 = 1 := by rw [← map_pow, upper_sq, map_one]
  have hu1 : α (upper (1 : F8)) ≠ 1 := by
    intro h
    have hu : upper (1 : F8) = 1 := α.injective (h.trans (map_one α).symm)
    have hh := congrArg (fun x : SL => (x : Matrix (Fin 2) (Fin 2) F8) 0 1) hu
    simpa [upper_coe] using hh
  obtain ⟨p, hp⟩ := involution_conjugate_upper (α (upper 1)) hu2 hu1
  let β : MulAut SL := MulAut.conj p * α
  have hβu : β (upper 1) = upper (1 : F8) := hp
  have hβv2 : (β (lower (1 : F8))) ^ 2 = 1 := by rw [← map_pow, lower_sq, map_one]
  have hβvu : β (lower (1 : F8)) ≠ upper 1 := by
    intro h
    exact upper_ne_lower (β.injective (hβu.trans h.symm))
  have hb : upper (1 : F8) * β (lower 1) * upper 1 =
      β (lower 1) * upper 1 * β (lower 1) := by
    simpa only [map_mul, hβu] using congrArg β upper_lower_braid
  obtain ⟨t, ht⟩ := braid_partner (β (lower 1)) hβv2 hβvu hb
  refine ⟨upper t * p, ?_, ?_⟩
  · change (upper t * p) * α (upper 1) * (upper t * p)⁻¹ = upper 1
    calc
      _ = upper t * (p * α (upper 1) * p⁻¹) * (upper t)⁻¹ := by
        simp only [mul_inv_rev, mul_assoc]
      _ = upper t * upper 1 * (upper t)⁻¹ := by rw [hp]
      _ = upper 1 := by
        rw [upper_inv, upper_mul, upper_mul]
        rw [show t + 1 + t = t + t + 1 by ac_rfl,
          CharTwo.add_self_eq_zero, zero_add]
  · change (upper t * p) * α (lower 1) * (upper t * p)⁻¹ = lower 1
    calc
      _ = upper t * β (lower 1) * (upper t)⁻¹ := by
        change (upper t * p) * α (lower 1) * (upper t * p)⁻¹ =
          upper t * (p * α (lower 1) * p⁻¹) * (upper t)⁻¹
        simp only [mul_inv_rev, mul_assoc]
      _ = lower 1 := ht

end Feit.G2SL2AutomorphismNormalizationR27
