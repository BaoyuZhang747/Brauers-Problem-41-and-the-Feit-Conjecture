import Feit.E6JucysMurphyScalarR43
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic

/-! The all-rank same-basis scalar deduction. Only individual normalized
Murphy eigenvalues and an actual tableau bijection are inputs. No product
eigenvalue or full-twist scalar is assumed. -/
noncomputable section
open scoped BigOperators
namespace Feit.HeckeFullTwistScalarR53

variable {Cells : Type*} [Fintype Cells]

def exponent (n : ℕ) (content : Cells → ℤ) : ℤ :=
  (Nat.choose n 2 : ℤ) + ∑ a, content a

theorem tableau_sum (n : ℕ) (content : Cells → ℤ) (labels : Fin n ≃ Cells) :
    (∑ k : Fin n, ((k.val : ℤ) + content (labels k))) = exponent n content := by
  have hn : (∑ k : Fin n, k.val) = Nat.choose n 2 := by
    calc
      (∑ k : Fin n, k.val) = ∑ k ∈ Finset.range n, k :=
        Fin.sum_univ_eq_sum_range (fun k : ℕ => k) n
      _ = Nat.choose n 2 := by rw [Finset.sum_range_id, Nat.choose_two_right]
  have hz : (∑ k : Fin n, (k.val : ℤ)) = (Nat.choose n 2 : ℤ) := by exact_mod_cast hn
  rw [Finset.sum_add_distrib, Equiv.sum_comp labels content, hz]
  rfl

variable {K V Tab : Type*} [Field K] [AddCommGroup V] [Module K V]
  (n : ℕ) (content : Cells → ℤ) (q : K) (hq : q ≠ 0)
  (b : Module.Basis Tab K V) (labels : Tab → (Fin n ≃ Cells))
  (Y M : Fin n → Module.End K V)
  (hnormalized : ∀ k, Y k = q ^ k.val • (1 + (q-1) • M k))
  (hseminormal : ∀ t k, (1 + (q-1) • M k) (b t) =
    q ^ content (labels t k) • b t)

include hq hnormalized hseminormal in
theorem individual_eigenvalue (t : Tab) (k : Fin n) :
    Y k (b t) = q ^ ((k.val : ℤ) + content (labels t k)) • b t := by
  rw [hnormalized, LinearMap.smul_apply, hseminormal, smul_smul]
  rw [← zpow_natCast q k.val, ← zpow_add₀ hq]

include hq hnormalized hseminormal in
theorem same_basis_product_scalar :
    (List.ofFn Y).prod = q ^ exponent n content • (1 : Module.End K V) := by
  apply b.ext
  intro t
  have h := E6JucysMurphyScalarR43.list_product_eigenvalue q hq Y
    (fun k => (k.val : ℤ) + content (labels t k)) (b t)
    (individual_eigenvalue n content q hq b labels Y M hnormalized hseminormal t)
    (List.ofFn (fun k : Fin n => k))
  simpa only [List.map_ofFn, Function.comp_def, List.sum_ofFn,
    tableau_sum, LinearMap.smul_apply, Module.End.one_apply] using h

include hq hnormalized hseminormal in
theorem same_component_full_twist (Delta : Module.End K V)
    (hproduct : Delta ^ 2 = (List.ofFn Y).prod) :
    Delta ^ 2 = q ^ exponent n content • (1 : Module.End K V) := by
  rw [hproduct, same_basis_product_scalar n content q hq b labels Y M hnormalized hseminormal]

end Feit.HeckeFullTwistScalarR53
