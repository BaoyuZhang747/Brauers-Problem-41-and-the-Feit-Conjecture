import Feit.ScalarTorusGeneratorsR3
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! An explicit finite cyclic pairing. A chosen generator is sent to the
usual complex exponential primitive root. More generally any actual
faithful complex character gives a perfect exponent-coordinate pairing.
This is a finite choice, not an identification with a fixed global
prime-to-characteristic root isomorphism. -/

noncomputable section
namespace Feit.CyclicComplexPairingR3

def complexRoot (n : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / n)) (Complex.exp_ne_zero _)

theorem complexRoot_primitive (n : ℕ) (hn : n ≠ 0) :
    IsPrimitiveRoot (complexRoot n) n :=
  IsPrimitiveRoot.coe_units_iff.mp (Complex.isPrimitiveRoot_exp n hn)

theorem complexRoot_order (n : ℕ) (hn : n ≠ 0) :
    orderOf (complexRoot n) = n := (complexRoot_primitive n hn).eq_orderOf.symm

variable {G : Type*} [CommGroup G] [Finite G] (g : G)
  (hg : ∀ x, x ∈ Subgroup.zpowers g)

def primitiveCharacter : G →* ℂˣ :=
  monoidHomOfForallMemZpowers hg (g' := complexRoot (Nat.card G)) (by
    rw [complexRoot_order _ Nat.card_pos.ne', orderOf_eq_card_of_forall_mem_zpowers hg])

@[simp] theorem primitiveCharacter_generator :
    primitiveCharacter g hg g = complexRoot (Nat.card G) :=
  monoidHomOfForallMemZpowers_apply_gen _ _

theorem primitiveCharacter_injective : Function.Injective (primitiveCharacter g hg) := by
  intro x y hxy
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
  rw [map_zpow, map_zpow, primitiveCharacter_generator] at hxy
  rw [zpow_eq_zpow_iff_modEq] at hxy ⊢
  simpa only [complexRoot_order _ Nat.card_pos.ne',
    orderOf_eq_card_of_forall_mem_zpowers hg] using hxy

variable (β : G →* ℂˣ)

def character (a : G) : G →* ℂˣ :=
  monoidHomOfForallMemZpowers hg (g' := β a) (by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg]
    exact (orderOf_map_dvd β a).trans (orderOf_dvd_natCard a))

omit [Finite G] in
@[simp] theorem character_generator (a : G) : character g hg β a g = β a :=
  monoidHomOfForallMemZpowers_apply_gen _ _

omit [Finite G] in
theorem character_zpow (a : G) (j : ℤ) : character g hg β a (g ^ j) = β a ^ j := by
  rw [map_zpow, character_generator]

def pairingHom : G →* (G →* ℂˣ) where
  toFun := character g hg β
  map_one' := (MonoidHom.eq_iff_eq_on_generator hg _ _).mpr (by simp)
  map_mul' a b := (MonoidHom.eq_iff_eq_on_generator hg _ _).mpr (by simp)

omit [Finite G] in
theorem pairing_exponents (i j : ℤ) :
    pairingHom g hg β (g ^ i) (g ^ j) = β g ^ (i*j) := by
  change character g hg β (g ^ i) (g ^ j) = _
  rw [character_zpow, map_zpow, ← zpow_mul]

omit [Finite G] in
theorem pairing_symmetric (a b : G) : pairingHom g hg β a b = pairingHom g hg β b a := by
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg a)
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg b)
  rw [pairing_exponents, pairing_exponents, mul_comm i j]

omit [Finite G] in
theorem pairing_injective (hβ : Function.Injective β) :
    Function.Injective (pairingHom g hg β) := by
  intro a b hab
  apply hβ
  simpa only [pairingHom, MonoidHom.coe_mk, OneHom.coe_mk, character_generator] using
    DFunLike.congr_fun hab g

theorem pairing_surjective (hβ : Function.Injective β) :
    Function.Surjective (pairingHom g hg β) := by
  intro χ
  let : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  have hprim : IsPrimitiveRoot (β g : ℂ) (Nat.card G) := by
    apply IsPrimitiveRoot.coe_units_iff.mpr
    apply IsPrimitiveRoot.iff_orderOf.mpr
    rw [orderOf_injective β hβ, orderOf_eq_card_of_forall_mem_zpowers hg]
  have hp : (χ g : ℂ) ^ Nat.card G = 1 := by
    have hh := congrArg (fun x : ℂˣ => (x : ℂ)) (map_pow χ g (Nat.card G))
    simpa only [pow_card_eq_one', map_one, Units.val_one, Units.val_pow_eq_pow_val] using hh.symm
  obtain ⟨j, _, hj⟩ := hprim.eq_pow_of_pow_eq_one hp
  refine ⟨g ^ j, (MonoidHom.eq_iff_eq_on_generator hg _ _).mpr ?_⟩
  change character g hg β (g ^ j) g = χ g
  rw [character_generator, map_pow]
  exact Units.ext hj

def pairingEquiv (hβ : Function.Injective β) : G ≃* (G →* ℂˣ) :=
  MulEquiv.ofBijective (pairingHom g hg β)
    ⟨pairing_injective g hg β hβ, pairing_surjective g hg β hβ⟩

@[simp] theorem pairingEquiv_generator (hβ : Function.Injective β) (a : G) :
    pairingEquiv g hg β hβ a g = β a := character_generator g hg β a

theorem pairingEquiv_exponents (hβ : Function.Injective β) (i j : ℤ) :
    pairingEquiv g hg β hβ (g ^ i) (g ^ j) = β g ^ (i*j) :=
  pairing_exponents g hg β i j

end Feit.CyclicComplexPairingR3
