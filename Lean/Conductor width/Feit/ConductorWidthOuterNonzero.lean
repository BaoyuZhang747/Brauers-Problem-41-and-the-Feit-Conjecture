import Feit.CharacterTypes
import Mathlib.GroupTheory.Index

/-! An actual complex representation whose restriction to an index-two
subgroup is irreducible cannot vanish on the whole outside coset. This is
a direct consequence of the integral character pairing, without a field
of-values assumption or an assumed distinction between extensions. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidth

variable {G V : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem exists_nonzero_outside_of_restriction_irreducible
    (N : Subgroup G) (hindex : N.index = 2) (ρ : Representation ℂ G V)
    (hρ : Representation.IsIrreducible (ρ.comp N.subtype)) :
    ∃ g : G, g ∉ N ∧ ρ.character g ≠ 0 := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype N := Subtype.fintype (fun g : G => g ∈ N)
  letI : Representation.IsIrreducible (ρ.comp N.subtype) := hρ
  letI : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  letI : Invertible (Nat.card N : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  by_contra! hz
  let f : G → ℂ := fun g => ρ.character g * ρ.character g⁻¹
  have hout : (∑ g : {g : G // g ∉ N}, f g.val) = 0 := by
    apply Finset.sum_eq_zero
    intro g _
    simp only [f, hz g.val g.property, zero_mul]
  have hsum : (∑ n : N, f n.val) = ∑ g : G, f g := by
    simpa only [hout, add_zero] using
      Fintype.sum_subtype_add_sum_subtype (fun g : G => g ∈ N) f
  have hG := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ
  have hN := Representation.card_inv_mul_sum_char_mul_char_eq_finrank
    (ρ.comp N.subtype) (ρ.comp N.subtype)
  rw [Representation.IsIrreducible.finrank_intertwiningMap_self, Nat.cast_one] at hN
  change (Nat.card N : ℂ)⁻¹ * (∑ n : N, f n.val) = 1 at hN
  change (Nat.card G : ℂ)⁻¹ * (∑ g : G, f g) =
    (Module.finrank ℂ (Representation.IntertwiningMap ρ ρ) : ℂ) at hG
  have hNG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hNN : (Nat.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hGsum := congrArg (fun z : ℂ => (Nat.card G : ℂ) * z) hG
  simp only [← mul_assoc, mul_inv_cancel₀ hNG, one_mul] at hGsum
  have hNsum := congrArg (fun z : ℂ => (Nat.card N : ℂ) * z) hN
  simp only [← mul_assoc, mul_inv_cancel₀ hNN, one_mul, mul_one] at hNsum
  have hc : Nat.card G = Nat.card N * 2 := by
    rw [← N.card_mul_index, hindex]
  have hm : (Nat.card N : ℂ) * 1 = (Nat.card N : ℂ) *
      (2 * (Module.finrank ℂ (Representation.IntertwiningMap ρ ρ) : ℂ)) := by
    calc
      _ = ∑ n : N, f n.val := by rw [mul_one]; exact hNsum.symm
      _ = ∑ g : G, f g := hsum
      _ = (Nat.card G : ℂ) * (Module.finrank ℂ (Representation.IntertwiningMap ρ ρ) : ℂ) := hGsum
      _ = _ := by rw [hc, Nat.cast_mul, Nat.cast_ofNat]; ring
  have he := (mul_left_cancel₀ hNN hm).symm
  have hn : 2 * Module.finrank ℂ (Representation.IntertwiningMap ρ ρ) = 1 := by
    exact_mod_cast he
  omega

end Feit.ConductorWidth
