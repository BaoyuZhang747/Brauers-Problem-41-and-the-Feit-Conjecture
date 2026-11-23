import Feit.SwappedFiniteFieldNorm
import Feit.CyclicActionOfPeriod

/-!
Actual finite semidirect carriers for the even-field split model of the
restriction-of-scalars torus. The external field generator has exact
order 2[L:K], although its action is only required to have that period.
For each base-field unit, the power relation and centralization are
constructed from the proved finite-field norm, not supplied as premises.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SwappedFiniteFieldCarrier
open SwappedFiniteFieldNorm

theorem iterate_even_pair {G : Type*} [CommGroup G] (p k : ℕ) (z : G × G) :
    (action p)^[2 * k] z = (z.1 ^ (p ^ (2 * k)), z.2 ^ (p ^ (2 * k))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    ext <;> simp [action, ← pow_mul, pow_add, Nat.mul_assoc]

variable (K E : Type*) [Field K] [Field E] [Algebra K E] [Finite E]
    (p : ℕ) (hcard : Nat.card K = p ^ 2)

abbrev period : ℕ := 2 * Module.finrank K E

theorem period_pos : 0 < period K E :=
  Nat.mul_pos (by decide) (Module.finrank_pos : 0 < Module.finrank K E)

include hcard in
theorem field_card : Nat.card E = p ^ period K E := by
  rw [Module.natCard_eq_pow_finrank (K := K), hcard, pow_mul]

include hcard in
theorem action_period (z : Eˣ × Eˣ) : (action p)^[period K E] z = z := by
  rw [iterate_even_pair]
  have hu (x : Eˣ) : x ^ (p ^ period K E) = x := by
    apply Units.ext
    change (x : E) ^ (p ^ period K E) = (x : E)
    rw [← field_card K E p hcard]
    let := Fintype.ofFinite E
    simpa only [Nat.card_eq_fintype_card] using FiniteField.pow_card (x : E)
  exact Prod.ext (hu z.1) (hu z.2)

def cyclicAction : Multiplicative (ZMod (period K E)) →* MulAut (Eˣ × Eˣ) :=
  CyclicActionOfPeriod.action (action p) (period K E) (period_pos K E)
    (action_period K E p hcard)

abbrev Extension := (Eˣ × Eˣ) ⋊[cyclicAction K E p hcard]
  Multiplicative (ZMod (period K E))

def generator : Extension K E p hcard :=
  SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod (period K E)))

theorem generator_order : orderOf (generator K E p hcard) = period K E := by
  exact (orderOf_injective
    (SemidirectProduct.inr : Multiplicative (ZMod (period K E)) →* Extension K E p hcard)
    SemidirectProduct.inr_injective _).trans (ZMod.addOrderOf_one _)

theorem action_generator (z : Eˣ × Eˣ) :
    cyclicAction K E p hcard (Multiplicative.ofAdd (1 : ZMod (period K E))) z =
      action p z := by
  rw [cyclicAction, CyclicActionOfPeriod.action_generator]
  rfl

/-- The literal prime-field torus point in its two-coordinate model. -/
def basePair (a : Kˣ) : Eˣ × Eˣ :=
  (Units.map (algebraMap K E) a, (Units.map (algebraMap K E) a) ^ p)

include hcard in
theorem basePair_fixed (a : Kˣ) : action p (basePair K E p a) = basePair K E p a := by
  have : Finite K := Finite.of_injective _ (algebraMap K E).injective
  have hu : a ^ (p ^ 2) = a := by
    apply Units.ext
    let := Fintype.ofFinite K
    simpa only [Units.val_pow_eq_pow_val, ← hcard, Nat.card_eq_fintype_card] using
      FiniteField.pow_card (a : K)
  apply Prod.ext
  · change ((Units.map (algebraMap K E).toMonoidHom a) ^ p) ^ p =
      Units.map (algebraMap K E).toMonoidHom a
    rw [← pow_mul, ← pow_two, ← map_pow, hu]
  · rfl

/-- The source's norm witness, already inside the actual finite cyclic
semidirect product. No prescribed power or commutation outcome is input. -/
theorem exists_lift (a : Kˣ) :
    ∃ h : Extension K E p hcard,
      h.right = Multiplicative.ofAdd (1 : ZMod (period K E)) ∧
      h ^ period K E = SemidirectProduct.inl (basePair K E p a) ∧
      ∀ b : Kˣ, Commute h (SemidirectProduct.inl (basePair K E p b)) := by
  obtain ⟨x, hx⟩ := SwappedFiniteFieldNorm.exists_norm K E p hcard a
  let h : Extension K E p hcard := ⟨(x, 1), Multiplicative.ofAdd 1⟩
  refine ⟨h, rfl, ?_, ?_⟩
  · apply SemidirectProduct.ext
    · have he := LangNormCarrier.semidirect_power_left (action p)
        (cyclicAction K E p hcard) (MonoidHom.id (Eˣ × Eˣ))
        (Multiplicative.ofAdd (1 : ZMod (period K E)))
        (action_generator K E p hcard) (x, 1) (period K E)
      exact he.trans hx
    · change SemidirectProduct.rightHom (h ^ period K E) = 1
      rw [map_pow]
      have he := pow_orderOf_eq_one (Multiplicative.ofAdd (1 : ZMod (period K E)))
      have ho : orderOf (Multiplicative.ofAdd (1 : ZMod (period K E))) = period K E :=
        ZMod.addOrderOf_one _
      rw [ho] at he
      exact he
  · intro b
    change h * SemidirectProduct.inl (basePair K E p b) =
      SemidirectProduct.inl (basePair K E p b) * h
    apply SemidirectProduct.ext
    · change (x, 1) * cyclicAction K E p hcard (Multiplicative.ofAdd 1)
        (basePair K E p b) = basePair K E p b * cyclicAction K E p hcard 1 (x, 1)
      rw [action_generator, basePair_fixed K E p hcard, map_one]
      exact mul_comm _ _
    · simp [h]

end Feit.SwappedFiniteFieldCarrier
