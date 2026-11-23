import Feit.TypeA4PairGlueFormR20

/-! The actual integral glue form is even. The proof uses its original integer
representatives and the odd denominator five; no lattice classification is
assumed. -/
noncomputable section
open scoped BigOperators
namespace Feit.TypeA4PairGlueEvenR20
open TypeADiagonalLatticesR8 TypeA4LatticeRationalFormR20
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20

theorem glued_even (x : glued) :
    ∃ m : ℤ, pairForm x.val x.val = ((2 * m : ℤ) : ℚ) := by
  obtain ⟨k, hk⟩ := glued_integral x x
  rcases x with ⟨⟨x₁, x₂⟩, hx⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (constant (Fin 5)).range x₁
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (constant (Fin 5)).range x₂
  have hkq : (5 : ℚ) * (k : ℚ) =
      5 * ((∑ i, (a i : ℚ) * (a i : ℚ)) +
        (∑ i, (b i : ℚ) * (b i : ℚ))) -
      ((∑ i, (a i : ℚ)) * (∑ i, (a i : ℚ)) +
        (∑ i, (b i : ℚ)) * (∑ i, (b i : ℚ))) := by
    have hf := hk
    change form (classOf (Fin 5) a) (classOf (Fin 5) a) +
      form (classOf (Fin 5) b) (classOf (Fin 5) b) = (k : ℚ) at hf
    rw [form_classOf, form_classOf] at hf
    linarith [hf]
  have hki : (5 : ℤ) * k =
      5 * ((∑ i, a i * a i) + (∑ i, b i * b i)) -
      ((∑ i, a i) * (∑ i, a i) + (∑ i, b i) * (∑ i, b i)) := by
    exact_mod_cast hkq
  have hmod := congrArg (fun z : ℤ => (z : ZMod 2)) hki
  have hsq (t : ZMod 2) : t * t = t := by
    fin_cases t
    · change (0 : ZMod 2) * 0 = 0
      exact zero_mul 0
    · change (1 : ZMod 2) * 1 = 1
      exact one_mul 1
  have hfive : (5 : ZMod 2) = 1 := by decide
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_sum,
    Int.cast_ofNat, hfive, one_mul, hsq, sub_self] at hmod
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mp hmod
  exact ⟨m, hk.trans (congrArg (fun z : ℤ => (z : ℚ)) hm)⟩

end Feit.TypeA4PairGlueEvenR20
