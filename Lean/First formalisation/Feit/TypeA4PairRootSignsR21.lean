import Feit.TypeA4PairRootDatumR21
import Feit.TypeA4PairGlueEvenR20

/-! Every actual norm-two root has coordinates of one sign in the original
E8 basis. The proof splits the integral coordinates into disjoint nonnegative
parts and uses the original even positive form; no simple-base hypothesis or
root enumeration is supplied. -/
noncomputable section
open scoped BigOperators
namespace Feit.TypeA4PairRootSignsR21
open Module TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4PairGlueEvenR20 TypeA4PairGlueReflectionR20
open TypeA4PairE8BasisR20 TypeA4PairE8ReflectionsR20 TypeA4PairRootDatumR21

theorem pairingHom_self_ge_two (x : glued) (hx : x ≠ 0) :
    2 ≤ pairingHom x x := by
  obtain ⟨m, hm⟩ := glued_even x
  have he : pairingHom x x = 2 * m := by
    apply Int.cast_injective (α := ℚ)
    rw [pairingHom_cast, formHom_apply]
    exact hm
  have hq : (0 : ℚ) < (pairingHom x x : ℚ) := by
    rw [pairingHom_cast, formHom_apply]
    exact glued_positive x hx
  have hp : (0 : ℤ) < pairingHom x x := by exact_mod_cast hq
  omega

theorem pairingHom_basisEquiv_pair (a b : Fin 8 → ℤ) :
    pairingHom (basisEquiv a) (basisEquiv b) =
      ∑ i, ∑ j, a i * b j * CartanMatrix.E₈ i j := by
  rw [pairingHom_symmetric, basisEquiv_sum a]
  simp only [map_sum, map_zsmul, Int.zsmul_eq_mul]
  simp only [pairingHom_symmetric (basisEquiv b), pairingHom_basisEquiv]
  simp only [Finset.mul_sum, mul_assoc]

theorem cartan_offdiag_nonpos (i j : Fin 8) (hij : i ≠ j) :
    CartanMatrix.E₈ i j ≤ 0 := by
  have h : CartanMatrix.E₈ i j ≤ if i = j then 2 else 0 := by
    fin_cases i <;> fin_cases j <;> decide
  simpa only [if_neg hij] using h

theorem pairingHom_nonpos_of_disjoint (a b : Fin 8 → ℤ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hab : ∀ i, a i * b i = 0) :
    pairingHom (basisEquiv a) (basisEquiv b) ≤ 0 := by
  rw [pairingHom_basisEquiv_pair]
  apply Finset.sum_nonpos
  intro i _
  apply Finset.sum_nonpos
  intro j _
  by_cases hij : i = j
  · subst j
    simp only [hab i, zero_mul, le_refl]
  · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (ha i) (hb j))
      (cartan_offdiag_nonpos i j hij)

theorem pairingHom_sub_self (x y : glued) :
    pairingHom (x - y) (x - y) =
      pairingHom x x - 2 * pairingHom x y + pairingHom y y := by
  rw [map_sub, pairingHom_symmetric (x - y) x, pairingHom_symmetric (x - y) y]
  simp only [map_sub]
  rw [pairingHom_symmetric y x]
  ring

theorem root_coordinates_same_sign (r : Root) :
    (∀ i, 0 ≤ basisEquiv.symm r.val i) ∨
      (∀ i, basisEquiv.symm r.val i ≤ 0) := by
  let a : Fin 8 → ℤ := basisEquiv.symm r.val
  let p : Fin 8 → ℤ := fun i => max (a i) 0
  let n : Fin 8 → ℤ := fun i => max (-a i) 0
  have hp : ∀ i, 0 ≤ p i := fun i => le_max_right _ _
  have hn : ∀ i, 0 ≤ n i := fun i => le_max_right _ _
  have hpn : ∀ i, p i * n i = 0 := by
    intro i
    dsimp only [p, n]
    by_cases hi : 0 ≤ a i
    · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), mul_zero]
    · rw [max_eq_right (le_of_not_ge hi), zero_mul]
  have hsplit : ∀ i, p i - n i = a i := by
    intro i
    dsimp only [p, n]
    by_cases hi : 0 ≤ a i
    · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), sub_zero]
    · have hi' : a i ≤ 0 := le_of_not_ge hi
      rw [max_eq_right hi', max_eq_left (neg_nonneg.mpr hi')]
      simp only [zero_sub, neg_neg]
  have hdecomp : basisEquiv p - basisEquiv n = r.val := by
    calc
      _ = basisEquiv (p - n) := (map_sub basisEquiv p n).symm
      _ = basisEquiv a := congrArg basisEquiv (funext hsplit)
      _ = r.val := basisEquiv.apply_symm_apply r.val
  have hcross := pairingHom_nonpos_of_disjoint p n hp hn hpn
  have hz : basisEquiv p = 0 ∨ basisEquiv n = 0 := by
    by_cases hp0 : basisEquiv p = 0
    · exact Or.inl hp0
    · right
      by_contra hn0
      have hp2 := pairingHom_self_ge_two (basisEquiv p) hp0
      have hn2 := pairingHom_self_ge_two (basisEquiv n) hn0
      have he := pairingHom_sub_self (basisEquiv p) (basisEquiv n)
      rw [hdecomp, pairingHom_self r.val r.property] at he
      linarith
  rcases hz with hp0 | hn0
  · right
    intro i
    have hpi : p i = 0 := by
      have he := congrArg (fun x : glued => basisEquiv.symm x i) hp0
      simpa only [basisEquiv.symm_apply_apply, map_zero, Pi.zero_apply] using he
    have hs := hsplit i
    change a i ≤ 0
    rw [← hs, hpi, zero_sub]
    exact neg_nonpos.mpr (hn i)
  · left
    intro i
    have hni : n i = 0 := by
      have he := congrArg (fun x : glued => basisEquiv.symm x i) hn0
      simpa only [basisEquiv.symm_apply_apply, map_zero, Pi.zero_apply] using he
    have hs := hsplit i
    change 0 ≤ a i
    rw [← hs, hni, sub_zero]
    exact hp i

end Feit.TypeA4PairRootSignsR21
