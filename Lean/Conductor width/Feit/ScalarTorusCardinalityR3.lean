import Feit.ScalarTorusNormDivisorsR3
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! The actual scalar fixed torus is the actual group of roots of unity
of order |Q^d-1|. Its exact cardinality and cyclicity are derived from
algebraic closedness and the nonvanishing of that order in the field. -/

noncomputable section
namespace Feit.ScalarTorusCardinalityR3
open FiniteTorusCharacterFourierR3 ScalarTorusNormR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteFrobeniusPowerTransformR3

theorem zpow_eq_one_iff_natAbs {G : Type*} [Group G] (x : G) (m : ℤ) :
    x ^ m = 1 ↔ x ^ m.natAbs = 1 := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simp
  · simp

variable (L : Type*) [Field L] (φ : MulAut Lˣ) (Q : ℤ)
  (hφ : ∀ x, φ x = x ^ Q)

include hφ in
theorem fixedTorus_eq_rootsOfUnity (d : ℕ) :
    fixedTorus φ d = rootsOfUnity (Q ^ d - 1).natAbs L := by
  ext x
  change (φ^[d] x = x) ↔ x ^ (Q ^ d - 1).natAbs = 1
  rw [← aut_pow_apply, aut_pow_zpow φ Q hφ]
  rw [← zpow_eq_one_iff_natAbs, zpow_sub, zpow_one, mul_inv_eq_one]

def rootsEquiv (d : ℕ) : fixedTorus φ d ≃* rootsOfUnity (Q ^ d - 1).natAbs L :=
  MulEquiv.subgroupCongr (fixedTorus_eq_rootsOfUnity L φ Q hφ d)

@[simp] theorem rootsEquiv_val (d : ℕ) (x : fixedTorus φ d) :
    (rootsEquiv L φ Q hφ d x).val = x.val := rfl

omit hφ φ in
theorem order_cast_ne_zero (d : ℕ) (hd : 0 < d) (hQ : (Q : L) = 0) :
    ((Q ^ d - 1).natAbs : L) ≠ 0 := by
  have hcast : ((Q ^ d - 1 : ℤ) : L) ≠ 0 := by
    simp only [Int.cast_sub, Int.cast_pow, Int.cast_one, hQ, zero_pow hd.ne', zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (Q ^ d - 1)
  · simpa only [hn, Int.natAbs_natCast, Int.cast_natCast] using hcast
  · simpa only [hn, Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg,
      Int.cast_natCast, neg_ne_zero] using hcast

variable [IsAlgClosed L]

include hφ in
theorem torus_card (d : ℕ) (hd : 0 < d) (hQ : (Q : L) = 0) :
    Nat.card (fixedTorus φ d) = (Q ^ d - 1).natAbs := by
  let : NeZero (((Q ^ d - 1).natAbs : ℕ) : L) := ⟨order_cast_ne_zero L Q d hd hQ⟩
  let : NeZero (Q ^ d - 1).natAbs := NeZero.of_neZero_natCast L
  rw [Nat.card_congr (rootsEquiv L φ Q hφ d).toEquiv]
  exact HasEnoughRootsOfUnity.natCard_rootsOfUnity L _

include hφ in
theorem torus_finite (d : ℕ) (hd : 0 < d) (hQ : (Q : L) = 0) :
    Finite (fixedTorus φ d) := by
  have hn : (Q ^ d - 1).natAbs ≠ 0 := by
    intro he
    exact order_cast_ne_zero L Q d hd hQ (by rw [he]; simp)
  apply Nat.finite_of_card_ne_zero
  rw [torus_card L φ Q hφ d hd hQ]
  exact hn

include hφ in
omit [IsAlgClosed L] in
theorem torus_isCyclic (d : ℕ) (hd : 0 < d) (hQ : (Q : L) = 0) :
    IsCyclic (fixedTorus φ d) := by
  let : NeZero (Q ^ d - 1).natAbs := ⟨by
    intro he
    exact order_cast_ne_zero L Q d hd hQ (by rw [he]; simp)⟩
  exact isCyclic_of_injective (rootsEquiv L φ Q hφ d).toMonoidHom
    (rootsEquiv L φ Q hφ d).injective

variable (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]

omit φ Q hφ [IsAlgClosed L] [Algebra.IsAlgebraic F L] in
theorem card_cast_zero : (Nat.card F : L) = 0 := by
  let := Fintype.ofFinite F
  have h := congrArg (algebraMap F L) (Nat.cast_card_eq_zero F)
  simpa only [map_natCast, map_zero, Fintype.card_eq_nat_card] using h

omit φ Q hφ in
theorem linear_card (d : ℕ) (hd : 0 < d) :
    Nat.card (fixedTorus (scalarFrobenius F L) d) = ((Nat.card F : ℤ)^d - 1).natAbs :=
  torus_card L _ (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using linear_apply F L x) d hd
    (by simpa only [Int.cast_natCast] using card_cast_zero L F)

omit φ Q hφ in
theorem unitary_card (d : ℕ) (hd : 0 < d) :
    Nat.card (fixedTorus (inverseFrobenius F L) d) = ((-(Nat.card F : ℤ))^d - 1).natAbs :=
  torus_card L _ (-(Nat.card F : ℤ)) (unitary_apply F L) d hd
    (by simpa only [Int.cast_neg, Int.cast_natCast, neg_eq_zero] using card_cast_zero L F)

end Feit.ScalarTorusCardinalityR3
