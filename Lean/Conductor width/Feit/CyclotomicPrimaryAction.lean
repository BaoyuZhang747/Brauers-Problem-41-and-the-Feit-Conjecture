import Feit.CyclotomicRootExclusion
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The nontrivial primary coefficient action from root exclusion

The action is the actual exponent action on a chosen primitive root in the
finite Galois ambient field. Excluding its primitive p-th-root power from K
produces an automorphism whose action minus one is a unit modulo p^b.
This is the precise primary-action step of `exc:canonical-cyclic-extension`.
-/

noncomputable section
namespace Feit.CyclotomicPrimaryAction

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The literal coefficient exponent action on roots, restricted to Gal(E/K). -/
def action (K : IntermediateField F E) {n : ℕ} [NeZero n]
    {ζ : E} (hζ : IsPrimitiveRoot ζ n) : K.fixingSubgroup →* (ZMod n)ˣ :=
  (hζ.autToPow F).comp K.fixingSubgroup.subtype

theorem action_spec (K : IntermediateField F E) {n : ℕ} [NeZero n]
    {ζ : E} (hζ : IsPrimitiveRoot ζ n) (σ : K.fixingSubgroup) :
    (σ : E ≃ₐ[F] E) ζ = ζ ^ (action K hζ σ : ZMod n).val :=
  (hζ.autToPow_spec F σ.val).symm

/-- For a unit modulo a prime power, failure of its difference from one
to be a unit means that its exponent is one modulo the prime. -/
theorem prime_dvd_val_sub_one_of_not_isUnit {p b : ℕ} (hp : p.Prime)
    (u : (ZMod (p ^ (b + 1)))ˣ) (hu : ¬IsUnit ((u : ZMod (p ^ (b + 1))) - 1)) :
    p ∣ (u : ZMod (p ^ (b + 1))).val - 1 := by
  letI : NeZero (p ^ (b + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hpos : 0 < (u : ZMod (p ^ (b + 1))).val := by
    by_contra h
    have hz : (u : ZMod (p ^ (b + 1))).val = 0 := by omega
    have hc := ZMod.val_coe_unit_coprime u
    rw [hz, Nat.coprime_zero_left] at hc
    exact (ne_of_gt (one_lt_pow₀ hp.one_lt (by omega))) hc
  have hcast : (((u : ZMod (p ^ (b + 1))).val - 1 : ℕ) : ZMod (p ^ (b + 1))) =
      (u : ZMod (p ^ (b + 1))) - 1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, Nat.cast_one]
  rw [← hcast, ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)] at hu
  exact not_not.mp hu

/-- An automorphism moving the primitive p-th-root power necessarily has
invertible action minus one on the full primary root group. -/
theorem isUnit_action_sub_one_of_moving {p b : ℕ} (hp : p.Prime)
    (K : IntermediateField F E) {ζ : E} (hζ : IsPrimitiveRoot ζ (p ^ (b + 1)))
    (σ : K.fixingSubgroup)
    (hmove : (σ : E ≃ₐ[F] E) (ζ ^ (p ^ b)) ≠ ζ ^ (p ^ b)) :
    letI : NeZero (p ^ (b + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    IsUnit ((action K hζ σ : ZMod (p ^ (b + 1))) - 1) := by
  letI : NeZero (p ^ (b + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_contra hu
  have hd := prime_dvd_val_sub_one_of_not_isUnit hp (action K hζ σ) hu
  have hpos : 0 < (action K hζ σ : ZMod (p ^ (b + 1))).val := by
    by_contra h
    have hz : (action K hζ σ : ZMod (p ^ (b + 1))).val = 0 := by omega
    have hc := ZMod.val_coe_unit_coprime (action K hζ σ)
    rw [hz, Nat.coprime_zero_left] at hc
    exact (ne_of_gt (one_lt_pow₀ hp.one_lt (by omega))) hc
  obtain ⟨t, ht⟩ := hd
  have he : (action K hζ σ : ZMod (p ^ (b + 1))).val = 1 + p * t := by omega
  have hroot : (ζ ^ (p ^ b)) ^ p = 1 := by
    rw [← pow_mul, ← pow_succ]
    exact hζ.pow_eq_one
  apply hmove
  rw [map_pow, action_spec K hζ, pow_right_comm, he, pow_add, pow_mul,
    hroot, one_pow, mul_one, pow_one]

variable [FiniteDimensional F E] [IsGalois F E]

/-- Root exclusion constructs the actual primary automorphism; invertibility
of its action is a conclusion rather than an input. -/
theorem exists_unit_action_sub_one {p b : ℕ} (hp : p.Prime)
    (K : IntermediateField F E) {ζ : E} (hζ : IsPrimitiveRoot ζ (p ^ (b + 1)))
    (hexclude : ζ ^ (p ^ b) ∉ K) :
    letI : NeZero (p ^ (b + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    ∃ σ : K.fixingSubgroup, IsUnit ((action K hζ σ : ZMod (p ^ (b + 1))) - 1) := by
  letI : NeZero (p ^ (b + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨σ, hσ⟩ := CyclotomicRootExclusion.exists_moving_automorphism K hexclude
  exact ⟨σ, isUnit_action_sub_one_of_moving hp K hζ σ hσ⟩

end Feit.CyclotomicPrimaryAction
