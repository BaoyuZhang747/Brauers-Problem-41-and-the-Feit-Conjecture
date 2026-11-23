import Feit.B3FaithfulProductLineR43
import Mathlib.LinearAlgebra.Basis.Basic

/-! The original intersection argument in b3_small_rank.tex lines44--55.
The published ordered Clifford monomial basis is supplied as a basis indexed
by finite subsets of the orthogonal basis. Factor elements have support only
on subsets of their own orthogonal summand. Disjoint summands force a common
element to be scalar. The published reversal norm on scalars, c -> c^2, then
forces the signs and yields the exact diagonal kernel needed by R43/R44.
Neither the scalar intersection nor the desired kernel is a source premise.
The actual Clifford basis, norm and factor embeddings remain explicit source
objects; this file does not reconstruct Clifford or low-rank Spin theory. -/

noncomputable section
set_option Elab.async false
namespace Feit.B3CliffordFactorKernelR44
open scoped MatrixGroups

variable {k C I : Type*} [Field k] [Ring C] [Algebra k C]
  (b : Module.Basis (Finset I) k C) (hb : b ∅ = 1)
  (W V : Finset I) (hWV : Disjoint W V)

include hb hWV in
/-- Only the empty ordered monomial can occur in both disjoint summands. -/
theorem scalar_of_two_supports (x : C)
    (hW : ∀ s, ¬s ⊆ W → b.repr x s = 0)
    (hV : ∀ s, ¬s ⊆ V → b.repr x s = 0) :
    ∃ c : k, x = algebraMap k C c := by
  classical
  let c := b.repr x ∅
  refine ⟨c, b.repr.injective ?_⟩
  have hrepr : b.repr (algebraMap k C c) = Finsupp.single ∅ c := by
    rw [Algebra.algebraMap_eq_smul_one, ← hb, map_smul, b.repr_self]
    simp
  rw [hrepr]
  ext s
  by_cases hs : s = ∅
  · subst s
    simp [c]
  · have hz : b.repr x s = 0 := by
      by_cases hsW : s ⊆ W
      · apply hV s
        intro hsV
        apply hs
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact Finset.disjoint_left.mp hWV (hsW hi) (hsV hi)
      · exact hW s hsW
    simp [hz, hs]

variable {F K N : Type*} [Field F] [Field K] [Group N]
  (j : SL(2, K) × SL(2, F) →* N)
  (clifford : N →* Cˣ) (hclifford : Function.Injective clifford)
  (hleft : Function.Injective (fun a : SL(2, K) => j (a, 1)))
  (hright : Function.Injective (fun a : SL(2, F) => j (1, a)))
  (hleftSupport : ∀ (a : SL(2, K)) s, ¬s ⊆ W →
    b.repr (clifford (j (a, 1)) : C) s = 0)
  (hrightSupport : ∀ (a : SL(2, F)) s, ¬s ⊆ V →
    b.repr (clifford (j (1, a)) : C) s = 0)
  (hnorm : ∀ (g : N) (c : k), (clifford g : C) = algebraMap k C c → c ^ 2 = 1)
  (hleftSign : ∀ a : SL(2, K), (clifford (j (a, 1)) : C) = -1 ↔
    (a : Matrix (Fin 2) (Fin 2) K) = -1)
  (hrightSign : ∀ a : SL(2, F), (clifford (j (1, a)) : C) = -1 ↔
    (a : Matrix (Fin 2) (Fin 2) F) = -1)

include hb hWV hclifford hleft hright hleftSupport hrightSupport hnorm hleftSign hrightSign in
/-- The exact two-factor kernel is derived from the same Clifford basis,
actual factor inclusions and scalar norm. The signs are shared, not two
independent involutions. -/
theorem diagonal_sign_kernel (x : SL(2, K) × SL(2, F)) :
    j x = 1 ↔ x = 1 ∨
      (x.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (x.2 : Matrix (Fin 2) (Fin 2) F) = -1 := by
  constructor
  · intro hx
    have hprod : j (x.1, 1) * j (1, x.2) = 1 := by
      rw [← map_mul]
      simpa only [Prod.mk_mul_mk, one_mul, mul_one] using hx
    have he : j (x.1, 1) = j (1, x.2⁻¹) := by
      rw [show j (1, x.2⁻¹) = (j (1, x.2))⁻¹ by
        simpa only [Prod.inv_mk, inv_one] using (map_inv j (1, x.2))]
      exact mul_eq_one_iff_eq_inv.mp hprod
    obtain ⟨c, hc⟩ := scalar_of_two_supports b hb W V hWV
      (clifford (j (x.1, 1)) : C) (hleftSupport x.1)
      (fun s hs => by rw [he]; exact hrightSupport x.2⁻¹ s hs)
    rcases sq_eq_one_iff.mp (hnorm (j (x.1, 1)) c hc) with hc1 | hcm
    · left
      have hj1 : j (x.1, 1) = 1 := by
        apply hclifford
        apply Units.ext
        simpa only [hc1, map_one, Units.val_one] using hc
      have hx1 : x.1 = 1 := hleft (hj1.trans (map_one j).symm)
      have hj2 : j (1, x.2) = 1 := by simpa only [hj1, one_mul] using hprod
      have hx2 : x.2 = 1 := hright (hj2.trans (map_one j).symm)
      exact Prod.ext hx1 hx2
    · right
      have hsign1 : (clifford (j (x.1, 1)) : C) = -1 := by
        simpa only [hcm, map_neg, map_one] using hc
      have hprodC : (clifford (j (x.1, 1)) : C) *
          (clifford (j (1, x.2)) : C) = 1 := by
        simpa only [map_mul, map_one, Units.val_mul, Units.val_one] using
          congrArg (fun g : N => (clifford g : C)) hprod
      have hsign2 : (clifford (j (1, x.2)) : C) = -1 := by
        rw [hsign1, neg_one_mul] at hprodC
        exact neg_eq_iff_eq_neg.mp hprodC
      exact ⟨(hleftSign x.1).mp hsign1, (hrightSign x.2).mp hsign2⟩
  · rintro (rfl | ⟨hx1, hx2⟩)
    · exact map_one j
    · apply hclifford
      apply Units.ext
      change (clifford (j x) : C) = (clifford 1 : C)
      have he : x = (x.1, 1) * (1, x.2) := by ext <;> simp
      rw [he, map_mul, map_mul, Units.val_mul,
        (hleftSign x.1).mpr hx1, (hrightSign x.2).mpr hx2]
      simp

end Feit.B3CliffordFactorKernelR44
