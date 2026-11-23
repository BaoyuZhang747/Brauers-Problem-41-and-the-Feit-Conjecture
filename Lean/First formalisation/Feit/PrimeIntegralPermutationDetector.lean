import Feit.IntegralBasicSetDetector
import Mathlib.Data.Fintype.Sigma

/-! The integral permutation-basis detector for every prime, including the
ternary case of the two-prime detector. Actual finite labelled copies of
residue weights supply the fixed point; no orbit partition is assumed. -/

noncomputable section
namespace Feit.PrimeIntegralPermutationDetector

open scoped BigOperators

variable {P B C : Type*} [Group P] [MulAction P B] [MulAction P C]

theorem exists_fixed_nonzero_weight {p : ℕ} [Fact p.Prime] [Fintype C]
    (hP : IsPGroup p P) (w : C → ZMod p)
    (hinv : ∀ (g : P) c, w (g • c) = w c) (hsum : ∑ c, w c ≠ 0) :
    ∃ c : C, (∀ g : P, g • c = c) ∧ w c ≠ 0 := by
  classical
  let W := {z : C × ℕ // z.2 < (w z.1).val}
  let e : W ≃ (Σ c : C, Fin (w c).val) :=
    { toFun := fun z => ⟨z.val.1, ⟨z.val.2, z.property⟩⟩
      invFun := fun z => ⟨(z.1, z.2.val), z.2.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let : Fintype W := Fintype.ofEquiv (Σ c : C, Fin (w c).val) e.symm
  let : MulAction P W :=
    { smul g z := ⟨(g • z.val.1, z.val.2), by simpa only [hinv] using z.property⟩
      one_smul z := Subtype.ext (Prod.ext (one_smul P z.val.1) rfl)
      mul_smul g h z := Subtype.ext (Prod.ext (mul_smul g h z.val.1) rfl) }
  have hc : Nat.card W = ∑ c, (w c).val := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_fin]
  have hn : ¬p ∣ Nat.card W := by
    intro hd
    apply hsum
    have hz := (ZMod.natCast_eq_zero_iff (Nat.card W) p).mpr hd
    simpa only [hc, Nat.cast_sum, ZMod.natCast_zmod_val] using hz
  obtain ⟨z, hz⟩ := hP.nonempty_fixed_point_of_prime_not_dvd_card W hn
  refine ⟨z.val.1, fun g => congrArg (fun t : W => t.val.1) (hz g), ?_⟩
  intro hw
  have hp := z.property
  simp only [hw, ZMod.val_zero, Nat.not_lt_zero] at hp

theorem exists_fixed_coefficient {p : ℕ} [Fact p.Prime] [Fintype C]
    (hP : IsPGroup p P) (a : B → C → ℤ) (b : C → B → ℤ)
    (ha : ∀ (g : P) i j, a (g • i) (g • j) = a i j)
    (hb : ∀ (g : P) j i, b (g • j) (g • i) = b j i)
    (i : B) (hi : ∀ g : P, g • i = i)
    (hdiag : ∑ j, a i j * b j i = 1) :
    ∃ j : C, (∀ g : P, g • j = j) ∧ (a i j : ZMod p) ≠ 0 := by
  have hinv : ∀ (g : P) j,
      ((a i (g • j) * b (g • j) i : ℤ) : ZMod p) = ((a i j * b j i : ℤ) : ZMod p) := by
    intro g j
    have h₁ := ha g i j
    have h₂ := hb g j i
    rw [hi g] at h₁ h₂
    rw [h₁, h₂]
  obtain ⟨j, hj, hn⟩ := exists_fixed_nonzero_weight hP
    (fun j => ((a i j * b j i : ℤ) : ZMod p)) hinv (by
      rw [← Int.cast_sum, hdiag, Int.cast_one]
      exact one_ne_zero)
  refine ⟨j, hj, ?_⟩
  intro hz
  exact hn (by simp [Int.cast_mul, hz])

open IntegralBasicSetDetector in
/-- The actual integral decomposition isomorphism, when equivariant, sends
a fixed basis vector to a vector with a fixed coefficient nonzero modulo p. -/
theorem exists_fixed_basis_coefficient {p : ℕ} [Fact p.Prime]
    [DecidableEq B] [Fintype C] (hP : IsPGroup p P)
    (T : (B → ℤ) ≃ₗ[ℤ] (C → ℤ))
    (hT : ∀ g : P, ∀ f, T (permute g f) = permute g (T f))
    (i : B) (hi : ∀ g : P, g • i = i) :
    ∃ j : C, (∀ g : P, g • j = j) ∧
      ((T (Pi.single i (1 : ℤ)) j : ℤ) : ZMod p) ≠ 0 := by
  classical
  let a : B → C → ℤ := fun i => T (Pi.single i 1)
  let b : C → B → ℤ := fun j => T.symm (Pi.single j 1)
  have ha : ∀ (g : P) i j, a (g • i) (g • j) = a i j := by
    intro g i j
    dsimp [a]
    rw [← permute_single, hT]
    simp [permute]
  have hb : ∀ (g : P) j i, b (g • j) (g • i) = b j i := by
    intro g j i
    dsimp [b]
    rw [← permute_single, inverse_equivariant T hT]
    simp [permute]
  have hexpand : (∑ j : C, (a i j) • Pi.single j (1 : ℤ)) = T (Pi.single i 1) := by
    simp_rw [← Pi.single_smul, smul_eq_mul, mul_one]
    exact LinearMap.sum_single_apply (fun _ : C => ℤ) (a i)
  have hdiag : ∑ j, a i j * b j i = 1 := by
    have he := congrFun (congrArg T.symm hexpand) i
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      LinearEquiv.symm_apply_apply, Pi.single_eq_same] at he
    exact he
  exact exists_fixed_coefficient hP a b ha hb i hi hdiag

end Feit.PrimeIntegralPermutationDetector
