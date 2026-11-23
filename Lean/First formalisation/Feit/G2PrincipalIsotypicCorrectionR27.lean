import Feit.G2PrincipalBlockMultiplicityR27

/-! The same generator-swapping operator has a derived diagonal correction on
one actual matrix block. The multiplicity space is the literal e00 range.
Original flag realization and the actual Gamma covariance/order remain separate
structural attachments; no decomposition or corrected-power premise is added. -/
noncomputable section
namespace Feit.G2PrincipalIsotypicCorrectionR27
open Feit.G2PrincipalBlockMultiplicityR27 Feit.G2PrincipalSplitR27
open Feit.G2PrincipalHeckeMatricesR26 Feit.G2PrincipalHeckeEvaluationR26
open Feit.G2PrincipalHeckeSwapR26 Feit.G2PrincipalSimpleSwapR27
open Feit.G2PrincipalScalarCharactersR26

def epsilon : Bool → ℚ | false => 1 | true => -1

theorem epsilon_sign (b : Bool) : epsilon b = 1 ∨ epsilon b = -1 := by
  cases b <;> simp [epsilon]

def scalar (q : ℚ) (b : Bool) : ℚ := (2 + epsilon b) * q

theorem scalar_ne_zero (q : ℚ) (hq : 1 < q) (b : Bool) : scalar q b ≠ 0 :=
  ne_of_gt (interchange_scalar_positive q (epsilon b) (by linarith) (epsilon_sign b))

def interchangeUnit (q : ℚ) (hq : 1 < q) (b : Bool) : Matˣ where
  val := T q (epsilon b)
  inv := (scalar q b)⁻¹ • T q (epsilon b)
  val_inv := by
    rw [mul_smul_comm, interchange_square q (epsilon b) (by linarith), smul_smul]
    change ((scalar q b)⁻¹ * scalar q b) • (1 : Mat) = 1
    rw [inv_mul_cancel₀ (scalar_ne_zero q hq b), one_smul]
  inv_val := by
    rw [smul_mul_assoc, interchange_square q (epsilon b) (by linarith), smul_smul]
    change ((scalar q b)⁻¹ * scalar q b) • (1 : Mat) = 1
    rw [inv_mul_cancel₀ (scalar_ne_zero q hq b), one_smul]

def matrixCoordinate : Bool → SplitTarget → Mat
  | false, z => z.2.1
  | true, z => z.2.2

def matrixEvaluation (q : ℚ) (hq : 1 < q) (b : Bool) : Hecke q →ₐ[ℚ] Mat :=
  evaluation q (epsilon b) (by linarith) (epsilon_sign b)

theorem matrixEvaluation_preimage (q : ℚ) (hq : 1 < q) (b : Bool) (z : SplitTarget) :
    matrixEvaluation q hq b ((splitEquiv q hq).symm z) = matrixCoordinate b z := by
  cases b
  · exact congrArg (fun a : SplitTarget => a.2.1) ((splitEquiv q hq).apply_symm_apply z)
  · exact congrArg (fun a : SplitTarget => a.2.2) ((splitEquiv q hq).apply_symm_apply z)

theorem character_preimage (q : ℚ) (hq : 1 < q) (a b : Bool) (z : SplitTarget) :
    character q a b ((splitEquiv q hq).symm z) = z.1 (a, b) :=
  congrArg (fun t : SplitTarget => t.1 (a, b)) ((splitEquiv q hq).apply_symm_apply z)

theorem matrixEvaluation_swap (q : ℚ) (hq : 1 < q) (b : Bool) (x : Hecke q) :
    matrixEvaluation q hq b (swap q x) =
      (interchangeUnit q hq b).val * matrixEvaluation q hq b x *
        (interchangeUnit q hq b).inv := by
  have hc := rational_covariance q (epsilon b) hq (epsilon_sign b) x
  change (interchangeUnit q hq b).val * matrixEvaluation q hq b x =
    matrixEvaluation q hq b (swap q x) * (interchangeUnit q hq b).val at hc
  rw [hc, mul_assoc, (interchangeUnit q hq b).val_inv, mul_one]

theorem split_swap_preimage (q : ℚ) (hq : 1 < q) (z : SplitTarget) :
    splitEquiv q hq (swap q ((splitEquiv q hq).symm z)) =
      ((fun p => z.1 (p.2, p.1)),
       (interchangeUnit q hq false).val * z.2.1 * (interchangeUnit q hq false).inv,
       (interchangeUnit q hq true).val * z.2.2 * (interchangeUnit q hq true).inv) := by
  apply Prod.ext
  · funext p
    change character q p.1 p.2 (swap q ((splitEquiv q hq).symm z)) = _
    have hc := congrArg (fun F : Hecke q →ₐ[ℚ] ℚ => F ((splitEquiv q hq).symm z))
      (character_swap q p.1 p.2)
    exact hc.trans (character_preimage q hq p.2 p.1 z)
  · apply Prod.ext
    · change matrixEvaluation q hq false (swap q ((splitEquiv q hq).symm z)) = _
      rw [matrixEvaluation_swap, matrixEvaluation_preimage]; rfl
    · change matrixEvaluation q hq true (swap q ((splitEquiv q hq).symm z)) = _
      rw [matrixEvaluation_swap, matrixEvaluation_preimage]; rfl

def liftUnit (b : Bool) (U : Matˣ) : SplitTargetˣ where
  val := if b then (1, 1, U.val) else (1, U.val, 1)
  inv := if b then (1, 1, U.inv) else (1, U.inv, 1)
  val_inv := by cases b <;> simp
  inv_val := by cases b <;> simp

theorem liftUnit_mul_block (b : Bool) (U : Matˣ) (M : Mat) :
    (liftUnit b U).val * block b M = block b (U.val * M) := by
  cases b <;> simp [liftUnit, block]

theorem block_mul_liftUnit (b : Bool) (U : Matˣ) (M : Mat) :
    block b M * (liftUnit b U).val = block b (M * U.val) := by
  cases b <;> simp [liftUnit, block]

theorem liftUnit_inv (b : Bool) (U : Matˣ) : (liftUnit b U)⁻¹ = liftUnit b U⁻¹ := by
  apply Units.ext
  cases b <;> rfl

theorem swap_preimage_block (q : ℚ) (hq : 1 < q) (b : Bool) (M : Mat) :
    swap q ((splitEquiv q hq).symm (block b M)) =
      (splitEquiv q hq).symm (block b
        ((interchangeUnit q hq b).val * M * (interchangeUnit q hq b).inv)) := by
  apply (splitEquiv q hq).injective
  rw [split_swap_preimage, AlgEquiv.apply_symm_apply]
  cases b <;> simp [block] <;> funext p <;> rfl

theorem swap_preimage_liftUnit (q : ℚ) (hq : 1 < q) (b : Bool) :
    swap q ((splitEquiv q hq).symm (liftUnit b (interchangeUnit q hq b)).val) =
      (splitEquiv q hq).symm (liftUnit b (interchangeUnit q hq b)).val := by
  apply (splitEquiv q hq).injective
  rw [split_swap_preimage, AlgEquiv.apply_symm_apply]
  cases b <;> simp [liftUnit, mul_assoc] <;> funext p <;> rfl

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  (q : ℚ) (hq : 1 < q) (ρ : Hecke q →ₐ[ℚ] Module.End ℚ V)
  (Γ : (Module.End ℚ V)ˣ)
  (hΓ : ∀ i : Fin 2, Γ.val * ρ (gen q i) = ρ (gen q i.rev) * Γ.val)

include hΓ in
theorem gamma_covariance (x : Hecke q) : Γ.val * ρ x = ρ (swap q x) * Γ.val := by
  refine CoxeterHeckePresentationR2.generator_induction ℚ CoxeterMatrix.G₂ (fun _ => q)
    (P := fun x => Γ.val * ρ x = ρ (swap q x) * Γ.val) ?_ ?_ ?_ ?_ x
  · intro r
    simp only [AlgHom.commutes, AlgEquiv.commutes]
    exact (Algebra.commutes r Γ.val).symm
  · intro i
    change Γ.val * ρ (gen q i) = ρ (swap q (gen q i)) * Γ.val
    rw [swap_generator]
    exact hΓ i
  · intro x y hx hy
    simp only [map_add, mul_add, add_mul, hx, hy]
  · intro x y hx hy
    simp only [map_mul]
    rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]

def actingUnit (b : Bool) : (Module.End ℚ V)ˣ :=
  Units.map (productAction q hq ρ).toMonoidHom (liftUnit b (interchangeUnit q hq b))

include hΓ in
theorem gamma_commutes_acting (b : Bool) : Commute Γ (actingUnit q hq ρ b) := by
  apply Units.ext
  change Γ.val * productAction q hq ρ (liftUnit b (interchangeUnit q hq b)).val =
    productAction q hq ρ (liftUnit b (interchangeUnit q hq b)).val * Γ.val
  simpa only [productAction, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    swap_preimage_liftUnit] using
    gamma_covariance q ρ Γ hΓ ((splitEquiv q hq).symm
      (liftUnit b (interchangeUnit q hq b)).val)

include hΓ in
theorem gamma_component (b : Bool) (M : Mat) :
    Γ.val * component q hq ρ b M = component q hq ρ b
      ((interchangeUnit q hq b).val * M * (interchangeUnit q hq b).inv) * Γ.val := by
  simpa only [component_apply, productAction, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    swap_preimage_block] using
    gamma_covariance q ρ Γ hΓ ((splitEquiv q hq).symm (block b M))

theorem acting_mul_component (b : Bool) (M : Mat) :
    (actingUnit q hq ρ b).val * component q hq ρ b M =
      component q hq ρ b ((interchangeUnit q hq b).val * M) := by
  change productAction q hq ρ (liftUnit b (interchangeUnit q hq b)).val *
    productAction q hq ρ (block b M) = _
  rw [← map_mul, liftUnit_mul_block]; rfl

theorem component_mul_acting (b : Bool) (M : Mat) :
    component q hq ρ b M * (actingUnit q hq ρ b).val =
      component q hq ρ b (M * (interchangeUnit q hq b).val) := by
  change productAction q hq ρ (block b M) *
    productAction q hq ρ (liftUnit b (interchangeUnit q hq b)).val = _
  rw [← map_mul, block_mul_liftUnit]; rfl

theorem acting_inv_mul_component (b : Bool) (M : Mat) :
    (actingUnit q hq ρ b).inv * component q hq ρ b M =
      component q hq ρ b ((interchangeUnit q hq b).inv * M) := by
  change productAction q hq ρ ((liftUnit b (interchangeUnit q hq b))⁻¹).val *
    productAction q hq ρ (block b M) = _
  rw [liftUnit_inv, ← map_mul, liftUnit_mul_block]; rfl

theorem component_mul_acting_inv (b : Bool) (M : Mat) :
    component q hq ρ b M * (actingUnit q hq ρ b).inv =
      component q hq ρ b (M * (interchangeUnit q hq b).inv) := by
  change productAction q hq ρ (block b M) *
    productAction q hq ρ ((liftUnit b (interchangeUnit q hq b))⁻¹).val = _
  rw [liftUnit_inv, ← map_mul, block_mul_liftUnit]; rfl

def corrected (b : Bool) : (Module.End ℚ V)ˣ := Γ * (actingUnit q hq ρ b)⁻¹

include hΓ in
theorem corrected_commutes (b : Bool) (M : Mat) :
    Commute (corrected q hq ρ Γ b).val (component q hq ρ b M) := by
  have hc := congrArg Units.val (gamma_commutes_acting q hq ρ Γ hΓ b).inv_right.eq
  change Γ.val * (actingUnit q hq ρ b).inv = (actingUnit q hq ρ b).inv * Γ.val at hc
  change (Γ.val * (actingUnit q hq ρ b).inv) * component q hq ρ b M =
    component q hq ρ b M * (Γ.val * (actingUnit q hq ρ b).inv)
  rw [hc]
  calc
    ((actingUnit q hq ρ b).inv * Γ.val) * component q hq ρ b M =
        (actingUnit q hq ρ b).inv * (Γ.val * component q hq ρ b M) := mul_assoc _ _ _
    _ = (actingUnit q hq ρ b).inv *
        (component q hq ρ b ((interchangeUnit q hq b).val * M *
          (interchangeUnit q hq b).inv) * Γ.val) := by rw [gamma_component q hq ρ Γ hΓ]
    _ = component q hq ρ b (M * (interchangeUnit q hq b).inv) * Γ.val := by
      rw [← mul_assoc, acting_inv_mul_component]
      simp only [← mul_assoc, Units.inv_val, one_mul]
    _ = component q hq ρ b M * ((actingUnit q hq ρ b).inv * Γ.val) := by
      rw [← component_mul_acting_inv, mul_assoc]

def multiplicityCorrection (b : Bool) :
    (Module.End ℚ (MultiplicitySpace q hq ρ b))ˣ :=
  multiplicityUnit q hq ρ b (corrected q hq ρ Γ b) (corrected_commutes q hq ρ Γ hΓ b)

include hΓ in
theorem correction_diagonal (b : Bool)
    (w : MultiplicitySpace q hq ρ b × MultiplicitySpace q hq ρ b) :
    (blockUnit q hq ρ b (corrected q hq ρ Γ b)
      (corrected_commutes q hq ρ Γ hΓ b)).val (multiplicityEquiv q hq ρ b w) =
    multiplicityEquiv q hq ρ b
      ((multiplicityCorrection q hq ρ Γ hΓ b).val w.1,
       (multiplicityCorrection q hq ρ Γ hΓ b).val w.2) :=
  diagonal_action q hq ρ b (corrected q hq ρ Γ b) (corrected_commutes q hq ρ Γ hΓ b) w

theorem acting_apply_block (b : Bool) (x : BlockSpace q hq ρ b) :
    (actingUnit q hq ρ b).val x.val =
      component q hq ρ b (interchangeUnit q hq b).val x.val := by
  have h := LinearMap.congr_fun (acting_mul_component q hq ρ b 1) x.val
  change (actingUnit q hq ρ b).val (component q hq ρ b 1 x.val) = _ at h
  simpa only [block_fixed, mul_one] using h

include hΓ in
theorem gamma_multiplicity_action (b : Bool)
    (w : MultiplicitySpace q hq ρ b × MultiplicitySpace q hq ρ b) :
    Γ.val (multiplicityEquiv q hq ρ b w).val =
      component q hq ρ b (T q (epsilon b))
        (multiplicityEquiv q hq ρ b
          ((multiplicityCorrection q hq ρ Γ hΓ b).val w.1,
           (multiplicityCorrection q hq ρ Γ hΓ b).val w.2)).val := by
  have hdc : actingUnit q hq ρ b * corrected q hq ρ Γ b = Γ := by
    change actingUnit q hq ρ b * (Γ * (actingUnit q hq ρ b)⁻¹) = Γ
    rw [← mul_assoc, (gamma_commutes_acting q hq ρ Γ hΓ b).eq.symm,
      mul_assoc, mul_inv_cancel, mul_one]
  have hd := congrArg Units.val hdc
  have ha := LinearMap.congr_fun hd (multiplicityEquiv q hq ρ b w).val
  have hc := congrArg Subtype.val (correction_diagonal q hq ρ Γ hΓ b w)
  change (corrected q hq ρ Γ b).val (multiplicityEquiv q hq ρ b w).val = _ at hc
  change (actingUnit q hq ρ b).val
    ((corrected q hq ρ Γ b).val (multiplicityEquiv q hq ρ b w).val) = _ at ha
  rw [hc, acting_apply_block] at ha
  exact ha.symm

theorem interchange_inv_square (b : Bool) :
    (interchangeUnit q hq b).inv * (interchangeUnit q hq b).inv =
      (scalar q b)⁻¹ • (1 : Mat) := by
  change ((scalar q b)⁻¹ • T q (epsilon b)) * ((scalar q b)⁻¹ • T q (epsilon b)) = _
  rw [smul_mul_assoc, mul_smul_comm, interchange_square q (epsilon b) (by linarith)]
  change (scalar q b)⁻¹ • ((scalar q b)⁻¹ • (scalar q b • (1 : Mat))) = _
  have hs : (scalar q b)⁻¹ • (scalar q b • (1 : Mat)) = (1 : Mat) := by
    rw [smul_smul, inv_mul_cancel₀ (scalar_ne_zero q hq b), one_smul]
  rw [hs]

theorem acting_inv_square_component (b : Bool) (M : Mat) :
    (actingUnit q hq ρ b).inv ^ 2 * component q hq ρ b M =
      (scalar q b)⁻¹ • component q hq ρ b M := by
  rw [pow_two, mul_assoc, acting_inv_mul_component, acting_inv_mul_component,
    ← mul_assoc, interchange_inv_square, smul_mul_assoc, one_mul, map_smul]

theorem acting_inv_square_apply (b : Bool) (w : MultiplicitySpace q hq ρ b) :
    ((actingUnit q hq ρ b).inv ^ 2) w.val = (scalar q b)⁻¹ • w.val := by
  have h := LinearMap.congr_fun
    (acting_inv_square_component q hq ρ b (unitMatrix 0 0)) w.val
  change ((actingUnit q hq ρ b).inv ^ 2)
    (component q hq ρ b (unitMatrix 0 0) w.val) =
      (scalar q b)⁻¹ • component q hq ρ b (unitMatrix 0 0) w.val at h
  simpa only [multiplicity_fixed] using h

theorem acting_inv_even_apply (b : Bool) (f : ℕ) (w : MultiplicitySpace q hq ρ b) :
    ((actingUnit q hq ρ b).inv ^ (2 * f)) w.val = (scalar q b)⁻¹ ^ f • w.val := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [show 2 * (f + 1) = 2 * f + 2 by omega, pow_add]
    change ((actingUnit q hq ρ b).inv ^ (2 * f))
      (((actingUnit q hq ρ b).inv ^ 2) w.val) = _
    rw [acting_inv_square_apply, map_smul, ih, smul_smul, pow_succ]
    rw [mul_comm]

include hΓ in
theorem corrected_even_pow (b : Bool) (f : ℕ) (horder : Γ ^ (2 * f) = 1) :
    (corrected q hq ρ Γ b).val ^ (2 * f) = (actingUnit q hq ρ b).inv ^ (2 * f) := by
  have hpow : corrected q hq ρ Γ b ^ (2 * f) = (actingUnit q hq ρ b)⁻¹ ^ (2 * f) := by
    change (Γ * (actingUnit q hq ρ b)⁻¹) ^ (2 * f) = _
    rw [(gamma_commutes_acting q hq ρ Γ hΓ b).inv_right.mul_pow, horder, one_mul]
  exact congrArg Units.val hpow

include hΓ in
theorem multiplicityCorrection_pow_apply (b : Bool) (n : ℕ)
    (w : MultiplicitySpace q hq ρ b) :
    (((multiplicityCorrection q hq ρ Γ hΓ b).val ^ n) w).val =
      ((corrected q hq ρ Γ b).val ^ n) w.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change (corrected q hq ρ Γ b).val
      ((((multiplicityCorrection q hq ρ Γ hΓ b).val ^ n) w).val) = _
    rw [ih]
    rfl

include hΓ in
theorem multiplicityCorrection_even_pow (b : Bool) (f : ℕ) (horder : Γ ^ (2 * f) = 1) :
    (multiplicityCorrection q hq ρ Γ hΓ b).val ^ (2 * f) =
      (scalar q b)⁻¹ ^ f • (1 : Module.End ℚ (MultiplicitySpace q hq ρ b)) := by
  ext w
  change (((multiplicityCorrection q hq ρ Γ hΓ b).val ^ (2 * f)) w).val =
    (scalar q b)⁻¹ ^ f • w.val
  rw [multiplicityCorrection_pow_apply, corrected_even_pow q hq ρ Γ hΓ b f horder,
    acting_inv_even_apply]

end Feit.G2PrincipalIsotypicCorrectionR27
