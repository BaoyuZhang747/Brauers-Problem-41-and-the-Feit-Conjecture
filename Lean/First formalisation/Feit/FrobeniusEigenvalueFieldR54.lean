import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.FieldTheory.Galois.Infinite

/-! The finite-support field step in current hc:ell-independence.
The support is the SAME nonzero alternating multiplicity support obtained
from the actual Frobenius moments. Its permutation by coefficient automorphisms
is derived in the original application using ExponentialSequenceAlgebraR11.
No fixed anchor, character-field membership or common root is assumed here. -/
noncomputable section
set_option Elab.async false

namespace Feit.FrobeniusEigenvalueFieldR54
open scoped BigOperators

variable {K : Type*} [Field K] [Algebra ℚ K] [DecidableEq K]

/-- A positive rational scalar cannot nontrivially permute a finite nonempty
set of nonzero elements. The actual product cancels inside the given field. -/
theorem rational_scale_eq_one
    (S : Finset K) (hS : S.Nonempty) (hz : ∀ x ∈ S, x ≠ 0)
    (r : ℚ) (hr : 0 < r)
    (himage : S.image (fun x => algebraMap ℚ K r * x) = S) : r = 1 := by
  classical
  have hrK : algebraMap ℚ K r ≠ 0 :=
    (map_ne_zero (algebraMap ℚ K)).mpr (ne_of_gt hr)
  have hp : (algebraMap ℚ K r) ^ S.card * (∏ x ∈ S, x) = ∏ x ∈ S, x := by
    calc
      _ = ∏ x ∈ S, algebraMap ℚ K r * x := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ = ∏ x ∈ S.image (fun x => algebraMap ℚ K r * x), x := by
        symm
        exact Finset.prod_image (fun x _ y _ h => mul_left_cancel₀ hrK h)
      _ = _ := by rw [himage]
  have hp0 : (∏ x ∈ S, x) ≠ 0 := Finset.prod_ne_zero_iff.mpr hz
  have hp1 : (algebraMap ℚ K r) ^ S.card = 1 :=
    mul_right_cancel₀ hp0 (by simpa only [one_mul] using hp)
  have hr1 : r ^ S.card = 1 :=
    (algebraMap ℚ K).injective (by simpa only [map_pow, map_one] using hp1)
  exact (pow_eq_one_iff_of_nonneg hr.le hS.card_ne_zero).mp hr1

/-- A rational-field automorphism preserving the actual finite support in
one q-power coset fixes its given nonzero anchor. -/
theorem anchor_fixed_of_support
    (S : Finset K) (mu : K) (hmu : mu ∈ S) (hmu0 : mu ≠ 0)
    (q : ℚ) (hq : 1 < q)
    (hcoset : ∀ x ∈ S, ∃ j : ℤ, x = mu * algebraMap ℚ K (q ^ j))
    (sigma : K ≃ₐ[ℚ] K) (himage : S.image sigma = S) : sigma mu = mu := by
  classical
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hmem : sigma mu ∈ S := by
    rw [← himage]
    exact Finset.mem_image.mpr ⟨mu, hmu, rfl⟩
  obtain ⟨j, hj⟩ := hcoset (sigma mu) hmem
  have hscale : ∀ x ∈ S, sigma x = algebraMap ℚ K (q ^ j) * x := by
    intro x hx
    obtain ⟨k, rfl⟩ := hcoset x hx
    rw [map_mul, sigma.commutes, hj]
    ac_rfl
  have hperm : S.image (fun x => algebraMap ℚ K (q ^ j) * x) = S := by
    calc
      _ = S.image sigma := Finset.image_congr (fun x hx => (hscale x hx).symm)
      _ = S := himage
  have hz : ∀ x ∈ S, x ≠ 0 := by
    intro x hx
    obtain ⟨k, rfl⟩ := hcoset x hx
    exact mul_ne_zero hmu0 ((map_ne_zero (algebraMap ℚ K)).mpr (ne_of_gt (zpow_pos hq0 k)))
  have hr := rational_scale_eq_one S ⟨mu, hmu⟩ hz (q ^ j) (zpow_pos hq0 j) hperm
  simpa only [hr, map_one, mul_one] using hj

/-- Once moment uniqueness gives support invariance for every automorphism
fixing the SAME character field, the actual anchor lies in that field. -/
theorem anchor_mem_of_support_invariant [IsGalois ℚ K]
    (L : IntermediateField ℚ K)
    (S : Finset K) (mu : K) (hmu : mu ∈ S) (hmu0 : mu ≠ 0)
    (q : ℚ) (hq : 1 < q)
    (hcoset : ∀ x ∈ S, ∃ j : ℤ, x = mu * algebraMap ℚ K (q ^ j))
    (hinvariant : ∀ sigma : K ≃ₐ[ℚ] K,
      sigma ∈ L.fixingSubgroup → S.image sigma = S) : mu ∈ L := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup L,
    IntermediateField.mem_fixedField_iff]
  intro sigma hsigma
  exact anchor_fixed_of_support S mu hmu hmu0 q hq hcoset sigma
    (hinvariant sigma hsigma)

end Feit.FrobeniusEigenvalueFieldR54
