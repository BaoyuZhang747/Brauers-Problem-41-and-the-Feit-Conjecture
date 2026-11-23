import Feit.Conductor
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! Actual additive complex characters from a prime-field functional.
The character is the primitive exponential character composed with the supplied
linear map. Surjectivity gives exact order and the literal cyclotomic value
field. Finite-field trace supplies such a functional without a nontriviality
or existence premise. No published mathematical input is introduced. -/

noncomputable section
namespace Feit.FiniteAdditiveCharacterFieldR2

variable (p : ℕ) [Fact p.Prime]

/-- The fixed primitive complex root used by the additive character. -/
def root : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)

theorem root_primitive : IsPrimitiveRoot (root p) p :=
  Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero

/-- The actual prime-field additive character. -/
def primeCharacter : AddChar (ZMod p) ℂ :=
  AddChar.zmodChar p (root_primitive p).pow_eq_one

@[simp] theorem primeCharacter_apply (x : ZMod p) :
    primeCharacter p x = root p ^ x.val := rfl

@[simp] theorem primeCharacter_one : primeCharacter p 1 = root p := by
  simp [primeCharacter, AddChar.zmodChar_apply, ZMod.val_one]

theorem primeCharacter_value_pow (x : ZMod p) :
    primeCharacter p x ^ p = 1 := by
  rw [primeCharacter_apply, ← pow_mul, mul_comm, pow_mul,
    (root_primitive p).pow_eq_one, one_pow]

theorem primeCharacter_field :
    characterField (primeCharacter p : ZMod p → ℂ) = cyclotomicField p := by
  apply le_antisymm
  · exact characterField_le_iff.mpr fun x =>
      mem_cyclotomicField_of_pow_eq_one (primeCharacter_value_pow p x)
  · rw [cyclotomicField_eq_adjoin_primitiveRoot
      (Fact.out : p.Prime).pos (root_primitive p)]
    apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    rcases Set.mem_singleton_iff.mp hz with rfl
    change root p ∈ characterField (primeCharacter p : ZMod p → ℂ)
    have hmem := mem_characterField (primeCharacter p : ZMod p → ℂ) (1 : ZMod p)
    rw [primeCharacter_one] at hmem
    exact hmem

section Functional
variable {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
  (L : V →ₗ[ZMod p] ZMod p)

/-- Precomposition by the actual prime-field linear functional. -/
def character : AddChar V ℂ :=
  (primeCharacter p).compAddMonoidHom L.toAddMonoidHom

@[simp] theorem character_apply (x : V) :
    character p L x = primeCharacter p (L x) := rfl

theorem character_value_pow (x : V) : character p L x ^ p = 1 :=
  primeCharacter_value_pow p (L x)

theorem character_pow : character p L ^ p = 1 := by
  ext x
  exact character_value_pow p L x

theorem character_ne_one (hL : Function.Surjective L) : character p L ≠ 1 := by
  obtain ⟨x, hx⟩ := hL 1
  intro h
  have he := congrArg (fun c : AddChar V ℂ => c x) h
  have hr : root p = 1 := by simpa only [character_apply, hx, primeCharacter_one, AddChar.one_apply] using he
  exact (root_primitive p).ne_one (Fact.out : p.Prime).one_lt hr

theorem character_order (hL : Function.Surjective L) : orderOf (character p L) = p :=
  orderOf_eq_prime (character_pow p L) (character_ne_one p L hL)

/-- Equality of actual intermediate fields in the fixed complex field. -/
theorem character_field (hL : Function.Surjective L) :
    characterField (character p L : V → ℂ) = cyclotomicField p := by
  change characterField ((primeCharacter p : ZMod p → ℂ) ∘ L) = _
  rw [characterField_comp_eq_of_surjective _ _ hL, primeCharacter_field]

/-- The same character as an actual one-dimensional unit-valued group character. -/
def linearCharacter : Multiplicative V →* ℂˣ where
  toFun x := (character p L).val_isUnit x.toAdd |>.unit
  map_one' := by
    apply Units.ext
    simp
  map_mul' x y := by
    apply Units.ext
    simp [AddChar.map_add_eq_mul]

@[simp] theorem linearCharacter_apply (x : Multiplicative V) :
    (linearCharacter p L x : ℂ) = character p L x.toAdd :=
  IsUnit.unit_spec _

theorem linearCharacter_pow : linearCharacter p L ^ p = 1 := by
  apply MonoidHom.ext
  intro x
  apply Units.ext
  change ((linearCharacter p L x : ℂ) ^ p) = 1
  rw [linearCharacter_apply]
  exact character_value_pow p L x.toAdd

theorem linearCharacter_ne_one (hL : Function.Surjective L) : linearCharacter p L ≠ 1 := by
  intro h
  apply character_ne_one p L hL
  ext x
  have he := congrArg (fun c : Multiplicative V →* ℂˣ => (c (Multiplicative.ofAdd x) : ℂ)) h
  simp only [linearCharacter_apply, MonoidHom.one_apply, Units.val_one] at he
  change character p L x = 1 at he
  exact he

theorem linearCharacter_order (hL : Function.Surjective L) :
    orderOf (linearCharacter p L) = p :=
  orderOf_eq_prime (linearCharacter_pow p L) (linearCharacter_ne_one p L hL)

theorem linearCharacter_field (hL : Function.Surjective L) :
    characterField (fun x : Multiplicative V => (linearCharacter p L x : ℂ)) =
      cyclotomicField p := by
  change characterField ((character p L : V → ℂ) ∘ Multiplicative.toAdd) = _
  rw [characterField_comp_eq_of_surjective _ _ Multiplicative.toAdd.surjective,
    character_field p L hL]

end Functional

/-- In characteristic two the cyclotomic field is the rational subfield. -/
theorem cyclotomic_two : cyclotomicField 2 = ⊥ := by
  apply le_antisymm _ bot_le
  apply IntermediateField.adjoin_le_iff.mpr
  intro z hz
  rcases sq_eq_one_iff.mp hz with rfl | rfl
  · exact one_mem _
  · exact neg_mem (one_mem _)

section Two
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  (L : V →ₗ[ZMod 2] ZMod 2)

theorem character_field_two (hL : Function.Surjective L) :
    characterField (character 2 L : V → ℂ) = ⊥ := by
  rw [character_field 2 L hL, cyclotomic_two]

theorem linearCharacter_field_two (hL : Function.Surjective L) :
    characterField (fun x : Multiplicative V => (linearCharacter 2 L x : ℂ)) = ⊥ := by
  rw [linearCharacter_field 2 L hL, cyclotomic_two]

end Two

section Trace
variable (F : Type*) [Field F] [Finite F] [Algebra (ZMod p) F]

/-- The actual finite-field trace is surjective by separability, even if its
value on one vanishes. -/
theorem trace_surjective : Function.Surjective (Algebra.trace (ZMod p) F) :=
  Algebra.trace_surjective (ZMod p) F

/-- The trace construction of the finite-field additive character. -/
def traceCharacter : AddChar F ℂ := character p (Algebra.trace (ZMod p) F)

theorem traceCharacter_order : orderOf (traceCharacter p F) = p :=
  character_order p _ (trace_surjective p F)

theorem traceCharacter_ne_one : traceCharacter p F ≠ 1 :=
  character_ne_one p _ (trace_surjective p F)

theorem traceCharacter_field :
    characterField (traceCharacter p F : F → ℂ) = cyclotomicField p :=
  character_field p _ (trace_surjective p F)

/-- The same trace character in the convention used for central linear characters. -/
def traceLinearCharacter : Multiplicative F →* ℂˣ :=
  linearCharacter p (Algebra.trace (ZMod p) F)

theorem traceLinearCharacter_order : orderOf (traceLinearCharacter p F) = p :=
  linearCharacter_order p _ (trace_surjective p F)

theorem traceLinearCharacter_field :
    characterField (fun x : Multiplicative F => (traceLinearCharacter p F x : ℂ)) =
      cyclotomicField p :=
  linearCharacter_field p _ (trace_surjective p F)

end Trace
end Feit.FiniteAdditiveCharacterFieldR2
