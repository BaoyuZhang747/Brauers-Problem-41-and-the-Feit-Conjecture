import Feit.TypeA4LatticeNormR20
import Feit.TypeA4PairGlueLatticeR20

/-! The actual positive definite rational form on the pair weight lattice
restricts to an integral form on the literal glue preimage. No Euclidean E8
recognition or supplied integral form is used. -/
noncomputable section
open scoped BigOperators
namespace Feit.TypeA4PairGlueFormR20
open TypeADiagonalLatticesR8 TypeA4LatticeDiscriminantR20
open TypeA4LatticeRationalFormR20 TypeA4LatticeNormR20
open TypeA4PairGlueLatticeR20

def pairForm (x y : WeightPair) : ℚ :=
  form x.1 y.1 + form x.2 y.2

theorem pairForm_add_left (x y z : WeightPair) :
    pairForm (x + y) z = pairForm x z + pairForm y z := by
  simp only [pairForm, Prod.fst_add, Prod.snd_add, map_add, AddMonoidHom.add_apply]
  ring

theorem pairForm_symmetric (x y : WeightPair) : pairForm x y = pairForm y x := by
  simp only [pairForm, form_symmetric]

theorem pairForm_nonneg (x : WeightPair) : 0 ≤ pairForm x x :=
  add_nonneg (form_nonneg x.1) (form_nonneg x.2)

theorem pairForm_eq_zero_iff (x : WeightPair) : pairForm x x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have ha := form_nonneg x.1
    have hb := form_nonneg x.2
    have h1 : form x.1 x.1 = 0 := by dsimp only [pairForm] at hx; linarith
    have h2 : form x.2 x.2 = 0 := by dsimp only [pairForm] at hx; linarith
    exact Prod.ext ((form_eq_zero_iff x.1).mp h1) ((form_eq_zero_iff x.2).mp h2)
  · rintro rfl
    simp [pairForm]

theorem glued_positive (x : glued) (hx : x ≠ 0) : 0 < pairForm x.val x.val := by
  apply lt_of_le_of_ne (pairForm_nonneg x.val)
  intro h
  exact hx (Subtype.ext ((pairForm_eq_zero_iff x.val).mp h.symm))

/-- The defining glue congruences force the denominator five to divide the
correction term in the actual centered-coordinate pairing. -/
theorem glued_integral (x y : glued) : ∃ z : ℤ, pairForm x.val y.val = (z : ℚ) := by
  rcases x with ⟨⟨x₁, x₂⟩, hx⟩
  rcases y with ⟨⟨y₁, y₂⟩, hy⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (constant (Fin 5)).range x₁
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (constant (Fin 5)).range x₂
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (constant (Fin 5)).range y₁
  obtain ⟨d, rfl⟩ := QuotientAddGroup.mk'_surjective (constant (Fin 5)).range y₂
  have hab : ((∑ i, b i : ℤ) : ZMod 5) = 2 * ((∑ i, a i : ℤ) : ZMod 5) := hx
  have hcd : ((∑ i, d i : ℤ) : ZMod 5) = 2 * ((∑ i, c i : ℤ) : ZMod 5) := hy
  have hdiv : (5 : ℤ) ∣ (∑ i, a i) * (∑ i, c i) + (∑ i, b i) * (∑ i, d i) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    simp only [Int.cast_add, Int.cast_mul]
    rw [hab, hcd]
    calc
      _ = 5 * (((∑ i, a i : ℤ) : ZMod 5) * ((∑ i, c i : ℤ) : ZMod 5)) := by ring
      _ = 0 := by rw [show (5 : ZMod 5) = 0 from by decide, zero_mul]
  obtain ⟨k, hk⟩ := hdiv
  have hkq : (∑ i, (a i : ℚ)) * (∑ i, (c i : ℚ)) +
      (∑ i, (b i : ℚ)) * (∑ i, (d i : ℚ)) = 5 * (k : ℚ) := by
    exact_mod_cast hk
  refine ⟨(∑ i, a i * c i) + (∑ i, b i * d i) - k, ?_⟩
  change form (classOf (Fin 5) a) (classOf (Fin 5) c) +
    form (classOf (Fin 5) b) (classOf (Fin 5) d) = _
  rw [form_classOf, form_classOf]
  push_cast
  linarith [hkq]

end Feit.TypeA4PairGlueFormR20
