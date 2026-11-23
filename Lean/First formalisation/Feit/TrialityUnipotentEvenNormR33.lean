import Feit.TrialityUnipotentMatricesR33
import Feit.TrialityUnipotentC4LineR32
import Mathlib.FieldTheory.Finite.Trace

/-! The manuscript's trace-one parameter in characteristic two, on the
actual finite field and the prescribed subsystem embedding. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityUnipotentEvenNormR33
open TrialityUnipotentMatricesR33 FiniteTorusNormR3
open scoped BigOperators MatrixGroups

variable {F k : Type*} [Field F] [Fintype F] [Field k] [Finite k] [Algebra F k]

abbrev sigma : k ≃+* k := (FiniteField.frobeniusAlgEquivOfAlgebraic F k).toRingEquiv
abbrev psi : MulAut (Multiplicative k) := additiveAut (sigma (F := F))

theorem psi_power_apply (n : ℕ) (c : Multiplicative k) :
    ((psi (F := F) ^ n) c).toAdd = c.toAdd ^ (Nat.card F ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply]
    change ((psi (F := F) ^ n) c).toAdd ^ Fintype.card F = _
    rw [ih, ← pow_mul, Nat.card_eq_fintype_card, pow_succ]

theorem psi_period : psi (F := F) (k := k) ^ Module.finrank F k = 1 := by
  apply MulEquiv.ext
  intro c
  apply Multiplicative.toAdd.injective
  have h := congrArg (fun e : k ≃ₐ[F] k => e c.toAdd)
    (pow_orderOf_eq_one (FiniteField.frobeniusAlgEquivOfAlgebraic F k))
  rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic] at h
  rw [psi_power_apply]
  simpa only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    Nat.card_eq_fintype_card, AlgEquiv.one_apply, MulAut.one_apply] using h

theorem norm_toAdd (n : ℕ) (c : Multiplicative k) :
    (normProduct (psi (F := F)) n c).toAdd =
      ∑ i ∈ Finset.range n, c.toAdd ^ (Nat.card F ^ i) := by
  induction n with
  | zero => simp [normProduct]
  | succ n ih =>
    rw [normProduct_succ, toAdd_mul, ih, psi_power_apply,
      Finset.sum_range_succ]

theorem norm_trace (c : k) :
    normProduct (psi (F := F)) (Module.finrank F k) (Multiplicative.ofAdd c) =
      Multiplicative.ofAdd (algebraMap F k (Algebra.trace F k c)) := by
  apply Multiplicative.toAdd.injective
  rw [norm_toAdd]
  exact (FiniteField.algebraMap_trace_eq_sum_pow F k c).symm

theorem exists_trace_one_norm :
    ∃ c : Multiplicative k, normProduct (psi (F := F)) (Module.finrank F k) c =
      Multiplicative.ofAdd (1 : k) := by
  obtain ⟨c, hc⟩ := Algebra.trace_surjective (K := F) (L := k) (1 : F)
  refine ⟨Multiplicative.ofAdd c, ?_⟩
  rw [norm_trace, hc, map_one]

/-- For a two-element base field every fixed parameter is 0 or 1. -/
theorem fixed_norm_surjective (hF : Nat.card F = 2) :
    ∀ y : Multiplicative k, psi (F := F) y = y →
      ∃ c : Multiplicative k,
        normProduct (psi (F := F)) (Module.finrank F k) c = y := by
  intro y hy
  have hsquare : y.toAdd ^ 2 = y.toAdd := by
    have h := congrArg Multiplicative.toAdd hy
    change y.toAdd ^ Fintype.card F = y.toAdd at h
    simpa only [← Nat.card_eq_fintype_card, hF] using h
  have hz : y.toAdd * (y.toAdd - 1) = 0 := by
    rw [mul_sub, mul_one, ← pow_two, hsquare, sub_self]
  rcases mul_eq_zero.mp hz with hzero | hone
  · have hyone : y = 1 := Multiplicative.toAdd.injective hzero
    subst y
    exact ⟨1, by simp [normProduct]⟩
  · have hyone : y = Multiplicative.ofAdd (1 : k) :=
      Multiplicative.toAdd.injective (sub_eq_zero.mp hone)
    rw [hyone]
    exact exists_trace_one_norm

variable {S : Type*} [Group S] [Finite S] [CharP k 2]

/-- Keep the concrete Frobenius opaque while applying the accepted carrier theorem. -/
private theorem lower_of_parameter_norm (sigma0 : k ≃+* k)
    (iota : SL(3, k) →* S) (hiota : Function.Injective iota)
    (phi : MulAut S)
    (he : ∀ M, phi (iota M) = iota (Matrix.SpecialLinearGroup.map
      sigma0.toRingHom M))
    (f : ℕ) (hphi : orderOf phi = 3 * f)
    (hperiod : additiveAut sigma0 ^ f = 1)
    (hnorm : ∀ y : Multiplicative k, additiveAut sigma0 y = y →
      ∃ c : Multiplicative k, normProduct (additiveAut sigma0) f c = y)
    (alpha : cyclotomicClosureˣ)
    (halpha : ((alpha : cyclotomicClosure) : ℂ) ^ (3 * f) = -1) :
    ∃ c : Multiplicative k,
      normProduct (additiveAut sigma0) f c = Multiplicative.ofAdd (1 : k) ∧
      TrialityUnipotentNormCarrierR32.word phi ((iota.comp additiveHom) c) ^ (3 * f) =
        SemidirectProduct.inl (iota (FieldPrimeCyclicTwelveMatricesR32.charTwoUnipotent (0 : k)) ^ 2) ∧
      CyclicNormCarrier.carrier
        (TrialityUnipotentNormCarrierR32.lower phi (iota (FieldPrimeCyclicTwelveMatricesR32.charTwoUnipotent (0 : k))))
        (TrialityUnipotentNormCarrierR32.word phi ((iota.comp additiveHom) c)) ⊓
          CyclicAutomorphismAmbient.normal phi =
        TrialityUnipotentNormCarrierR32.lower phi (iota (FieldPrimeCyclicTwelveMatricesR32.charTwoUnipotent (0 : k))) ∧
      CyclicAutomorphismAmbient.normal phi ⊔ CyclicNormCarrier.carrier
        (TrialityUnipotentNormCarrierR32.lower phi (iota (FieldPrimeCyclicTwelveMatricesR32.charTwoUnipotent (0 : k))))
        (TrialityUnipotentNormCarrierR32.word phi ((iota.comp additiveHom) c)) = ⊤ ∧
      Nat.card (CyclicNormCarrier.carrier
        (TrialityUnipotentNormCarrierR32.lower phi (iota (FieldPrimeCyclicTwelveMatricesR32.charTwoUnipotent (0 : k))))
        (TrialityUnipotentNormCarrierR32.word phi ((iota.comp additiveHom) c))) = 4 * (3 * f) ∧
      Nonempty (TrialityUnipotentC4LineR32.Data phi
        (iota (FieldPrimeCyclicTwelveMatricesR32.charTwoUnipotent (0 : k)))
        ((iota.comp additiveHom) c) alpha) := by
  obtain ⟨hu, hfu, hcomm, hequiv, htarget⟩ :=
    original_even (k := k) (S := S) iota hiota phi sigma0 he
  have hfix : additiveAut sigma0 (Multiplicative.ofAdd (1 : k)) = Multiplicative.ofAdd 1 := by
    apply Multiplicative.toAdd.injective
    exact map_one sigma0
  obtain ⟨c, hc, hp, hi, hcover, hcard, hline⟩ :=
    TrialityUnipotentC4LineR32.exists_norm_lower phi (additiveAut sigma0)
      (iota.comp additiveHom) f hphi hperiod hequiv
      (iota (FieldPrimeCyclicTwelveMatricesR32.charTwoUnipotent (0 : k))) hu hfu hcomm
      (Multiplicative.ofAdd (1 : k)) hfix htarget
      hnorm alpha halpha
  exact ⟨c, hc, hp, hi, hcover, hcard, hline⟩

/-- The same original I+J0 and a trace-selected x yield the full 3f lower pair. -/
theorem original_even_lower (hF : Nat.card F = 2)
    (iota : SL(3, k) →* S) (hiota : Function.Injective iota)
    (phi : MulAut S)
    (he : ∀ M, phi (iota M) = iota (Matrix.SpecialLinearGroup.map
      (sigma (F := F)).toRingHom M))
    (f : ℕ) (hf : Module.finrank F k = f) (hphi : orderOf phi = 3 * f)
    (alpha : cyclotomicClosureˣ)
    (halpha : ((alpha : cyclotomicClosure) : ℂ) ^ (3 * f) = -1) :
    ∃ c : Multiplicative k,
      normProduct (psi (F := F)) f c = Multiplicative.ofAdd (1 : k) ∧
      TrialityUnipotentNormCarrierR32.word phi ((iota.comp additiveHom) c) ^ (3 * f) =
        SemidirectProduct.inl (iota (FieldPrimeCyclicTwelveMatricesR32.charTwoUnipotent (0 : k)) ^ 2) ∧
      CyclicNormCarrier.carrier
        (TrialityUnipotentNormCarrierR32.lower phi (iota (FieldPrimeCyclicTwelveMatricesR32.charTwoUnipotent (0 : k))))
        (TrialityUnipotentNormCarrierR32.word phi ((iota.comp additiveHom) c)) ⊓
          CyclicAutomorphismAmbient.normal phi =
        TrialityUnipotentNormCarrierR32.lower phi (iota (FieldPrimeCyclicTwelveMatricesR32.charTwoUnipotent (0 : k))) ∧
      CyclicAutomorphismAmbient.normal phi ⊔ CyclicNormCarrier.carrier
        (TrialityUnipotentNormCarrierR32.lower phi (iota (FieldPrimeCyclicTwelveMatricesR32.charTwoUnipotent (0 : k))))
        (TrialityUnipotentNormCarrierR32.word phi ((iota.comp additiveHom) c)) = ⊤ ∧
      Nat.card (CyclicNormCarrier.carrier
        (TrialityUnipotentNormCarrierR32.lower phi (iota (FieldPrimeCyclicTwelveMatricesR32.charTwoUnipotent (0 : k))))
        (TrialityUnipotentNormCarrierR32.word phi ((iota.comp additiveHom) c))) = 4 * (3 * f) ∧
      Nonempty (TrialityUnipotentC4LineR32.Data phi
        (iota (FieldPrimeCyclicTwelveMatricesR32.charTwoUnipotent (0 : k)))
        ((iota.comp additiveHom) c) alpha) := by
  have hperiod : psi (F := F) (k := k) ^ f = 1 := by
    rw [← hf]
    exact psi_period
  have hnorm : ∀ y : Multiplicative k, psi (F := F) y = y →
      ∃ c : Multiplicative k, normProduct (psi (F := F)) f c = y := by
    rw [← hf]
    exact fixed_norm_surjective hF
  exact lower_of_parameter_norm (sigma (F := F) (k := k))
    iota hiota phi he f hphi hperiod hnorm alpha halpha

end Feit.TrialityUnipotentEvenNormR33
