import Feit.FiniteCyclicMatching
import Feit.CharacterExponent

/-! An explicit valid modulus for finite_cyclic.tex 95--101.
Any positive multiple of the actual exponent of E contains all upper
character values, the lower field, the scalar c and the quotient roots.
The essential order bound c^m=1 is derived from source power compatibility. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.FiniteCyclicAmbient
open FiniteCyclicCarrier FiniteCyclicMatching

variable {E : Type*} [Group E] [Finite E] (T : Subgroup E) [T.Normal]
  (hZT : Subgroup.centralizer (T : Set E) ≤ T)
  (ρ : OrdinaryIrreducibleCharacter T)
  (X : CharacterExtensions T (Irr.ofOrdinary ρ))

omit [Finite E] [T.Normal] in
theorem normal_field_le_upper : ρ.field ≤ X.val.field := by
  apply characterField_le_iff.mpr
  intro t
  change (Irr.ofOrdinary ρ) t ∈ X.val.field
  rw [← X.property t]
  exact mem_characterField _ (t : E)

omit [T.Normal] in
theorem upper_field_le (m : ℕ) (hm : Monoid.exponent E ∣ m) :
    X.val.field ≤ cyclotomicField m := by
  rw [← X.val.realization_field]
  exact X.val.realization.field_le_cyclotomic_exponent.trans (cyclotomicField_le_of_dvd hm)

omit [T.Normal] in
theorem upper_values_mem (m : ℕ) (hm : Monoid.exponent E ∣ m) (g : E) :
    X g ∈ cyclotomicField m :=
  upper_field_le T ρ X m hm (mem_characterField _ g)

variable (h : E) (c : ℂˣ)
  (hpower : ∀ j : ℕ, ∀ hj : h ^ j ∈ Subgroup.centralizer (T : Set E),
    c ^ j = FiniteCyclicCentralCharacter.line T hZT ρ ⟨h ^ j, hj⟩)

include hpower in
omit [Finite E] [T.Normal] in
theorem scalar_pow_exponent : c ^ Monoid.exponent E = 1 := by
  have hp := hpower (Monoid.exponent E)
    (by rw [Monoid.pow_exponent_eq_one]; exact (Subgroup.centralizer (T : Set E)).one_mem)
  have he : (⟨h ^ Monoid.exponent E, by
      rw [Monoid.pow_exponent_eq_one]; exact (Subgroup.centralizer (T : Set E)).one_mem⟩ :
      Subgroup.centralizer (T : Set E)) = 1 := Subtype.ext (Monoid.pow_exponent_eq_one h)
  rw [he, map_one] at hp
  exact hp

include hpower in
omit [Finite E] [T.Normal] in
theorem scalar_pow (m : ℕ) (hm : Monoid.exponent E ∣ m) : c ^ m = 1 := by
  obtain ⟨j, rfl⟩ := hm
  rw [pow_mul, scalar_pow_exponent T hZT ρ h c hpower, one_pow]

include hpower in
omit [Finite E] [T.Normal] in
theorem scalar_mem (m : ℕ) (hm : Monoid.exponent E ∣ m) : (c : ℂ) ∈ cyclotomicField m := by
  apply mem_cyclotomicField_of_pow_eq_one
  simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
    congrArg (fun z : ℂˣ => (z : ℂ)) (scalar_pow T hZT ρ h c hpower m hm)

include X hpower in
theorem baseField_le (m : ℕ) (hm : Monoid.exponent E ∣ m) :
    baseField T hZT ρ h c ≤ cyclotomicField m := by
  apply sup_le
  · exact (FiniteCyclicCentralCharacter.line_field_le T hZT ρ).trans
      ((normal_field_le_upper T ρ X).trans (upper_field_le T ρ X m hm))
  · apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    rcases Set.mem_singleton_iff.mp hz with rfl
    change ((c : ℂ) ^ orderOf (QuotientGroup.mk' T h)) ∈ cyclotomicField m
    simpa only [Units.val_pow_eq_pow_val, zpow_natCast] using
      (cyclotomicField m).pow_mem (scalar_mem T hZT ρ h c hpower m hm)
        (orderOf (QuotientGroup.mk' T h))

omit [Finite E] in
theorem quotient_order_dvd (m : ℕ) (hm : Monoid.exponent E ∣ m) :
    orderOf (QuotientGroup.mk' T h) ∣ m :=
  (orderOf_map_dvd (QuotientGroup.mk' T) h).trans ((Monoid.order_dvd_exponent h).trans hm)

omit [Finite E] in
theorem quotient_roots_mem (m : ℕ) (hm : Monoid.exponent E ∣ m)
    {z : ℂ} (hz : z ^ orderOf (QuotientGroup.mk' T h) = 1) :
    z ∈ cyclotomicField m := by
  apply mem_cyclotomicField_of_pow_eq_one
  obtain ⟨j, hj⟩ := quotient_order_dvd T h m hm
  rw [hj, pow_mul, hz, one_pow]

omit [Finite E] in
theorem quotient_card_roots_mem (hgen : Subgroup.zpowers (QuotientGroup.mk' T h) = ⊤)
    (m : ℕ) (hm : Monoid.exponent E ∣ m) {z : ℂ} (hz : z ^ Nat.card (E ⧸ T) = 1) :
    z ∈ cyclotomicField m := by
  apply quotient_roots_mem T h m hm
  rwa [orderOf_eq_card_of_zpowers_eq_top hgen]

/-- The modulus can be chosen explicitly without any field-existence input. -/
theorem exponent_positive : 0 < Monoid.exponent E :=
  Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite

include hpower in
theorem source_ambient :
    ∃ m : ℕ, 0 < m ∧ Monoid.exponent E ∣ m ∧
      baseField T hZT ρ h c ≤ cyclotomicField m ∧
      X.val.field ≤ cyclotomicField m ∧ c ^ m = 1 ∧
      ∀ z : ℂ, z ^ orderOf (QuotientGroup.mk' T h) = 1 → z ∈ cyclotomicField m :=
  ⟨Monoid.exponent E, exponent_positive, dvd_rfl,
    baseField_le T hZT ρ X h c hpower _ dvd_rfl,
    upper_field_le T ρ X _ dvd_rfl,
    scalar_pow_exponent T hZT ρ h c hpower,
    fun _ hz => quotient_roots_mem T h _ dvd_rfl hz⟩

end Feit.FiniteCyclicAmbient
