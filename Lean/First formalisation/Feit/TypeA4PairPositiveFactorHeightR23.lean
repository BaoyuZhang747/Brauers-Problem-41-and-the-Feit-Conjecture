import Feit.TypeA4PairRootLinearHeightR23
import Feit.TypeA4PairPositiveSimpleDecompositionR23

/-! The original K_i strictly raises the sum of coordinates other than i.
Its conjugating X_i matrices preserve these grades exactly. This derives
support from the actual generators; it asserts no converse membership rule. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairPositiveFactorHeightR23
open TypeA4PairGlueLatticeR20 TypeA4PairRootDatumR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairRootLinearHeightR23 TypeA4PairPositiveSimpleDecompositionR23

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

def StrictHeight (h : Index → ℤ) (u : (Matrix Index Index k)ˣ) : Prop :=
  ∀ a b, h a ≤ h b → u.val a b = (1 : Matrix Index Index k) a b

theorem strictHeight_one (h : Index → ℤ) : StrictHeight k h 1 := by
  intro a b hab
  rfl

theorem strictHeight_mul (h : Index → ℤ) (u v : (Matrix Index Index k)ˣ)
    (hu : StrictHeight k h u) (hv : StrictHeight k h v) :
    StrictHeight k h (u * v) := by
  intro a b hab
  have hprod : ((u.val - 1) * (v.val - 1)) a b = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro c hc
    change (u.val a c - (1 : Matrix Index Index k) a c) *
      (v.val c b - (1 : Matrix Index Index k) c b) = 0
    by_cases hac : h a ≤ h c
    · rw [hu a c hac, sub_self, zero_mul]
    · rw [hv c b (by omega), sub_self, mul_zero]
  have he : u.val * v.val =
      (u.val - 1) * (v.val - 1) + (u.val - 1) + (v.val - 1) + 1 := by
    noncomm_ring
  change (u.val * v.val) a b = (1 : Matrix Index Index k) a b
  rw [he]
  change ((u.val - 1) * (v.val - 1)) a b +
    (u.val a b - (1 : Matrix Index Index k) a b) +
    (v.val a b - (1 : Matrix Index Index k) a b) +
    (1 : Matrix Index Index k) a b = (1 : Matrix Index Index k) a b
  rw [hprod, hu a b hab, hv a b hab]
  simp only [sub_self, zero_add]

theorem grade_mul_strictZero (h : Index → ℤ) (A B : Matrix Index Index k)
    (hA : ∀ a b, h a ≠ h b → A a b = 0)
    (hB : ∀ a b, h a ≤ h b → B a b = 0) :
    ∀ a b, h a ≤ h b → (A * B) a b = 0 := by
  intro a b hab
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro c hc
  by_cases hac : h a = h c
  · rw [hB c b (by omega), mul_zero]
  · rw [hA a c hac, zero_mul]

theorem strictZero_mul_grade (h : Index → ℤ) (A B : Matrix Index Index k)
    (hA : ∀ a b, h a ≤ h b → A a b = 0)
    (hB : ∀ a b, h a ≠ h b → B a b = 0) :
    ∀ a b, h a ≤ h b → (A * B) a b = 0 := by
  intro a b hab
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro c hc
  by_cases hcb : h c = h b
  · rw [hA a c (by omega), zero_mul]
  · rw [hB c b hcb, mul_zero]

theorem strictHeight_conj_grade (h : Index → ℤ) (x y : (Matrix Index Index k)ˣ)
    (hx : ∀ a b, h a ≠ h b → x.val a b = 0)
    (hxi : ∀ a b, h a ≠ h b → (x⁻¹).val a b = 0)
    (hy : StrictHeight k h y) : StrictHeight k h (x * y * x⁻¹) := by
  have hzero : ∀ a b, h a ≤ h b → (y.val - 1) a b = 0 := by
    intro a b hab
    change y.val a b - (1 : Matrix Index Index k) a b = 0
    rw [hy a b hab, sub_self]
  have hp := strictZero_mul_grade k h (x.val * (y.val - 1)) (x⁻¹).val
    (grade_mul_strictZero k h x.val (y.val - 1) hx hzero) hxi
  have hinv : x.val * (x⁻¹).val = (1 : Matrix Index Index k) :=
    congrArg Units.val (mul_inv_cancel x)
  have he : (x * y * x⁻¹).val - 1 = x.val * (y.val - 1) * (x⁻¹).val := by
    change x.val * y.val * (x⁻¹).val - 1 = _
    rw [mul_sub, sub_mul, mul_one, hinv]
  intro a b hab
  have hh := hp a b hab
  rw [← he] at hh
  change (x * y * x⁻¹).val a b - (1 : Matrix Index Index k) a b = 0 at hh
  exact sub_eq_zero.mp hh

theorem strictHeight_conjugate_root (i j : Fin 8) (hij : i ≠ j) (t s : k) :
    StrictHeight k (indexHeight (partialHeight i))
      (rootHom k i (Multiplicative.ofAdd t) * rootHom k j (Multiplicative.ofAdd s) *
        (rootHom k i (Multiplicative.ofAdd t))⁻¹) := by
  have hi : partialHeight i (basisRoot i).val = 0 := by
    rw [partialHeight_basis, if_pos rfl]
  have hj : 0 < partialHeight i (basisRoot j).val := by
    rw [partialHeight_basis, if_neg hij.symm]
    norm_num
  apply strictHeight_conj_grade k (indexHeight (partialHeight i))
  · exact rootHom_entry_of_zero_shift k (partialHeight i) i hi t
  · have he : (rootHom k i (Multiplicative.ofAdd t))⁻¹ =
        rootHom k i (Multiplicative.ofAdd (-t)) := by
      simp only [ofAdd_neg, MonoidHom.map_inv]
    rw [he]
    exact rootHom_entry_of_zero_shift k (partialHeight i) i hi (-t)
  · exact rootHom_entry_of_positive_shift k (partialHeight i) j hj s

theorem strictHeight_of_mem_factor (i : Fin 8) (g : (Matrix Index Index k)ˣ)
    (hg : g ∈ positiveConjugateGenerated k i) :
    StrictHeight k (indexHeight (partialHeight i)) g := by
  refine Subgroup.closure_induction_right
    (p := fun u _ => StrictHeight k (indexHeight (partialHeight i)) u)
    (strictHeight_one k _) ?_ ?_ hg
  · rintro x hx y ⟨⟨⟨j, hij⟩, t, s⟩, rfl⟩ hp
    exact strictHeight_mul k _ x _ hp (strictHeight_conjugate_root k i j hij t s)
  · rintro x hx y ⟨⟨⟨j, hij⟩, t, s⟩, rfl⟩ hp
    have hh := strictHeight_mul k (indexHeight (partialHeight i)) x _ hp
      (strictHeight_conjugate_root k i j hij t (-s))
    simpa only [mul_inv_rev, inv_inv, ofAdd_neg, MonoidHom.map_inv, mul_assoc] using hh

end Feit.TypeA4PairPositiveFactorHeightR23
