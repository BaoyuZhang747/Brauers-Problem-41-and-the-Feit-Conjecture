import Feit.ProjectiveDualityCochainR2
import Feit.CyclotomicClosure

/-!
# Finite-order duality cochains

The coboundary relation is iterated on the actual finite quotient. Every
duality cochain value is consequently a root of unity and belongs to Qab.
No finiteness of its values or of the cochain's image is assumed.
-/

noncomputable section
namespace Feit.ProjectiveMatrixDuality

open ProjectiveCochains

theorem cochain_isOfFinOrder_of_coboundary
    {J K : Type*} [Group J] [Finite J] [Field K]
    (c : J → Kˣ) (hc : c 1 = 1)
    (hδ : ∀ q r, IsOfFinOrder (coboundary c q r)) (q : J) :
    IsOfFinOrder (c q) := by
  have hp (n : ℕ) : IsOfFinOrder ((c q) ^ n / c (q ^ n)) := by
    induction n with
    | zero =>
      simp only [pow_zero, hc, div_one]
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, one_pow 1⟩
    | succ n ih =>
      have he : (c q) ^ (n + 1) / c (q ^ (n + 1)) =
          ((c q) ^ n / c (q ^ n)) * coboundary c (q ^ n) q := by
        simp only [coboundary, pow_succ, div_eq_mul_inv, mul_assoc,
          inv_mul_cancel_left]
      rw [he]
      exact ih.mul (hδ (q ^ n) q)
  have hpow : IsOfFinOrder ((c q) ^ orderOf q) := by
    simpa only [pow_orderOf_eq_one, hc, div_one] using hp (orderOf q)
  exact hpow.of_pow (orderOf_pos q).ne'

/-- Apply the finite-quotient argument to the square relation derived from
the literal duality matrices, rather than assuming it as a new cochain axiom. -/
theorem duality_cochain_isOfFinOrder
    {G J K ι : Type*} [Group G] [Group J] [Finite J] [Field K]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (π : G →* J) (hπ : Function.Surjective π) (d : MulAut G)
    (hd : ∀ g, π (d g) = π g) (α : J → J → Kˣ)
    (hα : ∀ q r, IsOfFinOrder (α q r))
    (P : G → (Matrix ι ι K)ˣ)
    (hP : HasMatrixFactor (fun g h => α (π g) (π h))
      (fun g => (P g : Matrix ι ι K)))
    (c : J → Kˣ) (hc : c 1 = 1) (T : (Matrix ι ι K)ˣ)
    (hT : ∀ g, P (d g) = scalar (c (π g)) * MulAut.conj T (dual (P g)))
    (q : J) : IsOfFinOrder (c q) := by
  apply cochain_isOfFinOrder_of_coboundary c hc
  intro a b
  rw [coboundary_of_duality π hπ d hd α P hP c T hT a b]
  exact (hα a b).pow

theorem unit_mem_cyclotomicClosure_of_isOfFinOrder (a : ℂˣ) (ha : IsOfFinOrder a) :
    (a : ℂ) ∈ cyclotomicClosure := by
  obtain ⟨n, hn, hpow⟩ := ha.exists_pow_eq_one
  apply cyclotomicField_le_closure hn
  apply mem_cyclotomicField_of_pow_eq_one
  simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hpow

end Feit.ProjectiveMatrixDuality
