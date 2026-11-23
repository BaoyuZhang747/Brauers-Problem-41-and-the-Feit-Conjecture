import Feit.FiniteShapeDominanceR3

/-! Actual monomial convolution under prefixSum bounds. Adams substitution
scales the bound, finite products add bounds, and the coefficient at their
sum is the product of the original coefficients. This elementary algebra
does not assert Schur monomial triangularity or any eta functional identity. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteAdamsProductSupportR6
open MvPolynomial

variable {n : ℕ}

def padded (u : Fin n →₀ ℕ) (i : ℕ) : ℕ := if h : i<n then u ⟨i,h⟩ else 0

def prefixSum (u : Fin n →₀ ℕ) (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, padded u i

def PrefixLE (u v : Fin n →₀ ℕ) : Prop := ∀ k, prefixSum u k ≤ prefixSum v k

theorem padded_add (u v : Fin n →₀ ℕ) (i : ℕ) :
    padded (u+v) i = padded u i + padded v i := by
  unfold padded
  split_ifs <;> simp

theorem prefix_add (u v : Fin n →₀ ℕ) (k : ℕ) :
    prefixSum (u+v) k = prefixSum u k + prefixSum v k := by
  simp only [prefixSum, padded_add, Finset.sum_add_distrib]

theorem prefix_nsmul (d : ℕ) (u : Fin n →₀ ℕ) (k : ℕ) :
    prefixSum (d • u) k = d * prefixSum u k := by
  simp only [prefixSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold padded
  split_ifs <;> simp [smul_eq_mul]

theorem prefixLE_refl (u : Fin n →₀ ℕ) : PrefixLE u u := fun _ => le_rfl

theorem prefixLE_antisymm {u v : Fin n →₀ ℕ} (huv : PrefixLE u v)
    (hvu : PrefixLE v u) : u=v := by
  ext i
  have hp : prefixSum u i.val = prefixSum v i.val := le_antisymm (huv _) (hvu _)
  have hs : prefixSum u (i.val+1) = prefixSum v (i.val+1) := le_antisymm (huv _) (hvu _)
  simp only [prefixSum, Finset.sum_range_succ] at hs
  change prefixSum u i.val + padded u i.val = prefixSum v i.val + padded v i.val at hs
  rw [hp] at hs
  simpa only [padded, dif_pos i.isLt] using Nat.add_left_cancel hs

theorem prefixLE_add {u v a b : Fin n →₀ ℕ} (hu : PrefixLE u a) (hv : PrefixLE v b) :
    PrefixLE (u+v) (a+b) := by
  intro k
  simpa only [prefix_add] using Nat.add_le_add (hu k) (hv k)

theorem prefixLE_nsmul (d : ℕ) {u a : Fin n →₀ ℕ} (hu : PrefixLE u a) :
    PrefixLE (d • u) (d • a) := by
  intro k
  simpa only [prefix_nsmul] using Nat.mul_le_mul_left d (hu k)

theorem eq_of_sum_eq {u v a b : Fin n →₀ ℕ} (hu : PrefixLE u a) (hv : PrefixLE v b)
    (he : u+v=a+b) : u=a ∧ v=b := by
  have hfirst : u=a := by
    apply prefixLE_antisymm hu
    intro k
    have hs := congrArg (fun t => prefixSum t k) he
    simp only [prefix_add] at hs
    have hvk := hv k
    omega
  refine ⟨hfirst, ?_⟩
  rw [hfirst] at he
  exact add_left_cancel he

variable {R : Type*} [CommSemiring R]

def BoundedBy (f : MvPolynomial (Fin n) R) (a : Fin n →₀ ℕ) : Prop :=
  ∀ u, f.coeff u ≠ 0 → PrefixLE u a

theorem bounded_one : BoundedBy (1 : MvPolynomial (Fin n) R) 0 := by
  intro u hu
  have hz : u=0 := by
    by_contra hn
    simp [coeff_one,hn,Ne.symm hn] at hu
  subst u
  exact prefixLE_refl _

theorem bounded_mul {f g : MvPolynomial (Fin n) R} {a b : Fin n →₀ ℕ}
    (hf : BoundedBy f a) (hg : BoundedBy g b) : BoundedBy (f*g) (a+b) := by
  intro u hu
  rw [coeff_mul] at hu
  obtain ⟨⟨v,w⟩, hvw, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  have hv := hf v (left_ne_zero_of_mul hn)
  have hw := hg w (right_ne_zero_of_mul hn)
  rw [← Finset.mem_antidiagonal.mp hvw]
  exact prefixLE_add hv hw

theorem coeff_mul_top {f g : MvPolynomial (Fin n) R} {a b : Fin n →₀ ℕ}
    (hf : BoundedBy f a) (hg : BoundedBy g b) :
    (f*g).coeff (a+b) = f.coeff a * g.coeff b := by
  rw [coeff_mul, Finset.sum_eq_single (a,b)]
  · rintro ⟨u,v⟩ huv hne
    by_cases hfu : f.coeff u=0
    · rw [hfu,zero_mul]
    by_cases hgv : g.coeff v=0
    · rw [hgv,mul_zero]
    have he := eq_of_sum_eq (hf u hfu) (hg v hgv) (Finset.mem_antidiagonal.mp huv)
    exact False.elim (hne (Prod.ext he.1 he.2))
  · simp

variable {O : Type*} [DecidableEq O]

theorem bounded_prod (s : Finset O) (f : O → MvPolynomial (Fin n) R)
    (a : O → Fin n →₀ ℕ) (hf : ∀ o∈s, BoundedBy (f o) (a o)) :
    BoundedBy (∏ o∈s, f o) (∑ o∈s, a o) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty,Finset.sum_empty] using (bounded_one (n:=n) (R:=R))
  | @insert o s ho ih =>
    rw [Finset.prod_insert ho,Finset.sum_insert ho]
    exact bounded_mul (hf o (Finset.mem_insert_self _ _))
      (ih (fun q hq => hf q (Finset.mem_insert_of_mem hq)))

theorem coeff_prod_top (s : Finset O) (f : O → MvPolynomial (Fin n) R)
    (a : O → Fin n →₀ ℕ) (hf : ∀ o∈s, BoundedBy (f o) (a o)) :
    (∏ o∈s, f o).coeff (∑ o∈s, a o) = ∏ o∈s, (f o).coeff (a o) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert o s ho ih =>
    have hs : ∀ q∈s, BoundedBy (f q) (a q) := fun q hq => hf q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert ho,Finset.sum_insert ho,
      coeff_mul_top (hf o (Finset.mem_insert_self _ _)) (bounded_prod s f a hs),
      ih hs, Finset.prod_insert ho]

end Feit.FiniteAdamsProductSupportR6
