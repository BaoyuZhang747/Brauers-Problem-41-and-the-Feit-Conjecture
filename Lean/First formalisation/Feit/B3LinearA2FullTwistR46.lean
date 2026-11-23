import Feit.E6JucysMurphyScalarR43

/-! The actual A2 full-twist calculation in the linear B3 branch.
The three rows are the contents of (3), (2,1), (1,1,1). Only the
individual Murphy eigenvalues on the SAME original seminormal basis are
source inputs (Hu--Mathas Remark2.2 and Theorem3.9). The word product and
the scalar exponents6,3,0 are derived here. Neither a full-twist scalar
nor a scalar-square conclusion for the corrected B3 operator is assumed.
The dictionary to the original HL component remains a precise source input. -/
noncomputable section
open scoped BigOperators
set_option Elab.async false
namespace Feit.B3LinearA2FullTwistR46

def content (shape cell : Fin 3) : ℤ :=
  ![![0,1,2], ![0,1,-1], ![0,-1,-2]] shape cell

def exponent (shape : Fin 3) : ℕ := ![6,3,0] shape

theorem exponent_sum (shape : Fin 3) (labels : Equiv.Perm (Fin 3)) :
    (∑ k : Fin 3, ((k.val : ℤ) + content shape (labels k))) = exponent shape := by
  rw [Finset.sum_add_distrib, Equiv.sum_comp labels (content shape)]
  have hbase : (∑ k : Fin 3, (k.val : ℤ)) = 3 := by decide
  rw [hbase]
  fin_cases shape <;> norm_num [content, exponent, Fin.sum_univ_succ]

def murphy {A : Type*} [Monoid A] (T1 T2 : A) (k : Fin 3) : A :=
  ![1, T1 * T1, T2 * (T1 * T1) * T2] k

theorem full_twist_product {A : Type*} [Monoid A] (T1 T2 : A)
    (hbraid : T1 * T2 * T1 = T2 * T1 * T2) :
    (T1 * T2 * T1) ^ 2 = (List.ofFn (murphy T1 T2)).prod := by
  calc
    (T1 * T2 * T1) ^ 2 = (T1 * T2 * T1) * (T2 * T1 * T2) := by
      simpa only [pow_two] using congrArg (fun x => (T1 * T2 * T1) * x) hbraid
    _ = T1 * (T2 * T1 * T2) * T1 * T2 := by simp only [mul_assoc]
    _ = T1 * (T1 * T2 * T1) * T1 * T2 := by rw [← hbraid]
    _ = (List.ofFn (murphy T1 T2)).prod := by
      simp [murphy, List.ofFn_succ, mul_assoc]

variable {K V Tab : Type*} [Field K] [AddCommGroup V] [Module K V]
  (shape : Fin 3) (q : K) (hq : q ≠ 0)
  (T1 T2 : Module.End K V)
  (hbraid : T1 * T2 * T1 = T2 * T1 * T2)
  (basis : Module.Basis Tab K V) (labels : Tab → Equiv.Perm (Fin 3))
  (hMurphy : ∀ t k, murphy T1 T2 k (basis t) =
    q ^ ((k.val : ℤ) + content shape (labels t k)) • basis t)

include hq hbraid hMurphy in
theorem full_twist_scalar :
    (T1 * T2 * T1) ^ 2 = q ^ exponent shape • (1 : Module.End K V) := by
  rw [full_twist_product T1 T2 hbraid]
  apply basis.ext
  intro t
  have h := E6JucysMurphyScalarR43.list_product_eigenvalue q hq (murphy T1 T2)
    (fun k => (k.val : ℤ) + content shape (labels t k)) (basis t)
    (hMurphy t) (List.ofFn (fun k : Fin 3 => k))
  simpa only [List.map_ofFn, Function.comp_def, List.sum_ofFn, exponent_sum,
    zpow_natCast, LinearMap.smul_apply, Module.End.one_apply] using h

theorem map_murphy {A B : Type*} [Monoid A] [Monoid B]
    (f : A →* B) (a b : A) (k : Fin 3) :
    f (murphy a b k) = murphy (f a) (f b) k := by
  fin_cases k <;> simp [murphy, map_mul]

theorem original_component_square {A : Type*} [Ring A] [Algebra K A]
    (shape : Fin 3) (q : K) (hq : q ≠ 0) (a b : A)
    (hab : a * b * a = b * a * b)
    (sigma : A →ₐ[K] Module.End K V) (hsigma : Function.Injective sigma)
    (basis : Module.Basis Tab K V) (labels : Tab → Equiv.Perm (Fin 3))
    (hMurphy : ∀ t k, sigma (murphy a b k) (basis t) =
      q ^ ((k.val : ℤ) + content shape (labels t k)) • basis t) :
    (a * b * a) ^ 2 = q ^ exponent shape • (1 : A) := by
  apply hsigma
  have hb : sigma a * sigma b * sigma a = sigma b * sigma a * sigma b := by
    simpa only [map_mul] using congrArg sigma hab
  have he : ∀ t k, murphy (sigma a) (sigma b) k (basis t) =
      q ^ ((k.val : ℤ) + content shape (labels t k)) • basis t := by
    intro t k
    have hm := congrArg (fun T : Module.End K V => T (basis t))
      (map_murphy sigma.toMonoidHom a b k)
    exact hm.symm.trans (hMurphy t k)
  simpa only [map_pow, map_mul, map_smul, map_one] using
    full_twist_scalar shape q hq (sigma a) (sigma b) hb basis labels he

end Feit.B3LinearA2FullTwistR46
