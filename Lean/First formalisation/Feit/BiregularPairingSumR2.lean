import Feit.VirtualFiberProductSource

/-! The exact finite sum behind the actual left-right permutation character.
Its product-character multiplicity is the original restriction multiplicity. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.BiregularPairingSumR2

variable {N M : Type} [Group N] [Group M] [Fintype N] [Fintype M]
  (j : M →* N) (χ : Irr N) (ψ : Irr M)

def fixedPointTrace (x : N × M) : ℂ :=
  ∑ t : N, if x.1 = t * j x.2 * t⁻¹ then 1 else 0

omit [Fintype M] in
theorem sum_left (m : M) :
    ∑ n : N, fixedPointTrace j (n, m) * χ n⁻¹ =
      (Nat.card N : ℂ) * χ (j m)⁻¹ := by
  simp only [fixedPointTrace, Finset.sum_mul]
  rw [Finset.sum_comm]
  have he (t : N) :
      (∑ n : N, (if n = t * j m * t⁻¹ then (1 : ℂ) else 0) * χ n⁻¹) = χ (j m)⁻¹ := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [mul_inv_rev, inv_inv, ← mul_assoc, Irr.apply_conj]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

theorem pairing :
    characterInnerProduct (fun x : N × M => χ x.1 * star (ψ x.2)) (fixedPointTrace j) =
      characterInnerProduct (fun m : M => χ (j m)) (ψ : M → ℂ) := by
  have hsum :
      (∑ x : N × M, fixedPointTrace j x * (χ x.1⁻¹ * star (ψ x.2⁻¹))) =
        (Nat.card N : ℂ) * ∑ m : M, ψ m * χ (j m)⁻¹ := by
    have hψ (m : M) : star (ψ m⁻¹) = ψ m := by
      rw [VirtualFiberProduct.irr_inv, star_star]
    simp only [hψ]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc
      _ = ∑ m : M, (∑ n : N, fixedPointTrace j (n, m) * χ n⁻¹) * ψ m := by
        apply Finset.sum_congr rfl
        intro m _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro n _
        ring
      _ = ∑ m : M, ((Nat.card N : ℂ) * χ (j m)⁻¹) * ψ m := by simp only [sum_left]
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        ring
  unfold characterInnerProduct
  rw [Subsingleton.elim (Fintype.ofFinite (N × M)) (inferInstance : Fintype (N × M)),
    Subsingleton.elim (Fintype.ofFinite M) (inferInstance : Fintype M)]
  change (Nat.card (N × M) : ℂ)⁻¹ *
    (∑ x : N × M, fixedPointTrace j x * (χ x.1⁻¹ * star (ψ x.2⁻¹))) = _
  rw [hsum, Nat.card_prod, Nat.cast_mul, mul_inv_rev]
  have hn : (Nat.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp only [mul_assoc, inv_mul_cancel_left₀ hn, map_inv]

end Feit.BiregularPairingSumR2
