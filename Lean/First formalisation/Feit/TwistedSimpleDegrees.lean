import Feit.TwistedSimpleModules
import Mathlib.GroupTheory.PGroup

/-!
# Dimensions of actual simple twisted-algebra modules

Source: `parts/abelian_two_detector.tex`, lines 94–98. The dimension formula
is derived from the actual matrix decomposition and explicit simple-module
coordinates; it is not an input. The characteristic restriction is exactly
the Maschke restriction needed by the previously proved averaging argument.
-/

noncomputable section
namespace Feit.TwistedGroupAlgebra

open ProjectiveCochains ProjectiveObstruction

variable {P K : Type*} [CommGroup P] [Fintype P] [DecidableEq P] [Field K]
variable (f : P → P → Kˣ) (hf : IsTwoCocycle f) (hn : IsNormalized f)
variable (M : Type*) [AddCommGroup M] [Module K M]
variable [Module (algebra f hf hn) M] [IsScalarTower K (algebra f hf hn) M]

/-- All actual simple modules have the same square dimension. -/
theorem simple_finrank_sq [IsAlgClosed K] [IsSimpleModule (algebra f hf hn) M]
    (hchar : ¬ ringChar K ∣ Fintype.card P) :
    Module.finrank K M * Module.finrank K M = Nat.card (P ⧸ radical f hf) := by
  obtain ⟨n, d, hd, ⟨E⟩, hsq⟩ := exists_matrix_blocks_same_size f hf hn hchar
  obtain ⟨i, hi⟩ := exists_simpleModule_finrank d E M
  rw [hi]
  exact hsq i

/-- A simple module is actually finite dimensional, without this being a premise. -/
theorem simple_finiteDimensional [IsAlgClosed K] [IsSimpleModule (algebra f hf hn) M]
    (hchar : ¬ ringChar K ∣ Fintype.card P) : FiniteDimensional K M := by
  obtain ⟨n, d, hd, ⟨E⟩, hsq⟩ := exists_matrix_blocks_same_size f hf hn hchar
  obtain ⟨i, ⟨e⟩⟩ := exists_simpleModule_coordinates d E M
  exact FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective

/-- Over a two-group the checked degree is a power of two. -/
theorem simple_finrank_is_two_power [IsAlgClosed K]
    [IsSimpleModule (algebra f hf hn) M]
    (hchar : ¬ ringChar K ∣ Fintype.card P) (hP : IsPGroup 2 P) :
    ∃ k : ℕ, Module.finrank K M = 2 ^ k := by
  have hsq := simple_finrank_sq f hf hn M hchar
  obtain ⟨n, hn'⟩ := (hP.to_quotient (radical f hf)).exists_card_eq
  have hdvd : Module.finrank K M ∣ 2 ^ n := by
    rw [← hn', ← hsq]
    exact dvd_mul_right _ _
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  exact ⟨k, hk⟩

omit [DecidableEq P] in
/-- For a two-group, characteristic different from two is precisely enough
for the preceding averaging argument. -/
theorem char_not_dvd_card_of_two_group (hP : IsPGroup 2 P) (hchar : ringChar K ≠ 2) :
    ¬ ringChar K ∣ Fintype.card P := by
  obtain ⟨n, hn'⟩ := hP.exists_card_eq
  rw [Nat.card_eq_fintype_card] at hn'
  rw [hn']
  intro h
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hz
  · have hd := hp.dvd_of_dvd_pow h
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · exact hp.ne_one h1
    · exact hchar h2
  · simp [hz] at h

end Feit.TwistedGroupAlgebra
