import Feit.ScalarTorusCardinalityR3

/-! Choose one genuine generator at a common scalar-torus level. Its
actual norms generate every divisor-level torus. The norm exponent is
the signed integer quotient, not its absolute value. This makes no
identification with the manuscript's fixed global duality convention. -/

noncomputable section
namespace Feit.ScalarTorusGeneratorsR3
open FiniteTorusCharacterFourierR3 FiniteTorusNormR3 ScalarTorusNormR3
open ScalarTorusNormDivisorsR3 ScalarTorusCardinalityR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteFrobeniusPowerTransformR3

theorem generates_image {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    ∀ y, y ∈ Subgroup.zpowers (f g) := by
  intro y
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, by rw [← map_zpow, hk]⟩

variable (L : Type*) [Field L] (φ : MulAut Lˣ) (Q : ℤ)
  (hφ : ∀ x, φ x = x ^ Q)

def generator (m : ℕ) (hm : 0 < m) (hQ : (Q : L) = 0) : fixedTorus φ m := by
  letI := torus_isCyclic L φ Q hφ m hm hQ
  exact Classical.choose (IsCyclic.exists_generator (α := fixedTorus φ m))

theorem generator_generates (m : ℕ) (hm : 0 < m) (hQ : (Q : L) = 0) :
    ∀ x, x ∈ Subgroup.zpowers (generator L φ Q hφ m hm hQ) := by
  letI := torus_isCyclic L φ Q hφ m hm hQ
  exact Classical.choose_spec (IsCyclic.exists_generator (α := fixedTorus φ m))

include hφ in
theorem normTo_zpow_quotient (m d : ℕ) (hd : 0 < d) (hdiv : d ∣ m)
    (hQ : Q ^ d ≠ 1) (x : fixedTorus φ m) :
    (normTo φ m d hdiv x).val = x.val ^ ((Q ^ m - 1) / (Q ^ d - 1)) := by
  obtain ⟨s, rfl⟩ := hdiv
  rw [normTo_mul φ d s hd, norm_zpow φ Q hφ]
  congr 1
  rw [pow_mul, ← geom_sum_mul (Q ^ d) s, Int.mul_ediv_cancel _ (sub_ne_zero.mpr hQ)]

variable [IsAlgClosed L]

theorem generator_order (m : ℕ) (hm : 0 < m) (hQ : (Q : L) = 0) :
    orderOf (generator L φ Q hφ m hm hQ) = (Q ^ m - 1).natAbs := by
  rw [orderOf_eq_card_of_forall_mem_zpowers (generator_generates L φ Q hφ m hm hQ)]
  exact torus_card L φ Q hφ m hm hQ

theorem norm_generator_generates (m d : ℕ) (hm : 0 < m) (hd : 0 < d)
    (hdiv : d ∣ m) (hQ : (Q : L) = 0) (hQneg : Q ^ d ≠ -1) :
    ∀ x, x ∈ Subgroup.zpowers (normTo φ m d hdiv (generator L φ Q hφ m hm hQ)) :=
  generates_image (normTo φ m d hdiv)
    (normTo_surjective_of_power L φ Q hφ m d hm hd hdiv hQneg)
    _ (generator_generates L φ Q hφ m hm hQ)

theorem norm_generator_order (m d : ℕ) (hm : 0 < m) (hd : 0 < d)
    (hdiv : d ∣ m) (hQ : (Q : L) = 0) (hQneg : Q ^ d ≠ -1) :
    orderOf (normTo φ m d hdiv (generator L φ Q hφ m hm hQ)) =
      (Q ^ d - 1).natAbs := by
  rw [orderOf_eq_card_of_forall_mem_zpowers
    (norm_generator_generates L φ Q hφ m d hm hd hdiv hQ hQneg)]
  exact torus_card L φ Q hφ d hd hQ

section FiniteBase
variable (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]

omit [IsAlgClosed L] φ Q hφ in
def linearGenerator (m : ℕ) (hm : 0 < m) : fixedTorus (scalarFrobenius F L) m :=
  generator L _ (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using linear_apply F L x) m hm
    (by simpa only [Int.cast_natCast] using card_cast_zero L F)

omit [IsAlgClosed L] φ Q hφ in
def unitaryGenerator (m : ℕ) (hm : 0 < m) : fixedTorus (inverseFrobenius F L) m :=
  generator L _ (-(Nat.card F : ℤ)) (unitary_apply F L) m hm
    (by simpa only [Int.cast_neg, Int.cast_natCast, neg_eq_zero] using card_cast_zero L F)

omit φ Q hφ in
theorem linear_norm_generator (m d : ℕ) (hm : 0 < m) (hd : 0 < d) (hdiv : d ∣ m) :
    (∀ x, x ∈ Subgroup.zpowers
      (normTo (scalarFrobenius F L) m d hdiv (linearGenerator L F m hm))) ∧
    orderOf (normTo (scalarFrobenius F L) m d hdiv (linearGenerator L F m hm)) =
      ((Nat.card F : ℤ) ^ d - 1).natAbs ∧
    (normTo (scalarFrobenius F L) m d hdiv (linearGenerator L F m hm)).val =
      (linearGenerator L F m hm).val ^
        (((Nat.card F : ℤ) ^ m - 1) / ((Nat.card F : ℤ) ^ d - 1)) := by
  have hneg : (Nat.card F : ℤ) ^ d ≠ -1 := by
    have h : 0 ≤ (Nat.card F : ℤ) ^ d := pow_nonneg (by positivity) _
    omega
  refine ⟨norm_generator_generates L _ _ _ m d hm hd hdiv _ hneg,
    norm_generator_order L _ _ _ m d hm hd hdiv _ hneg, ?_⟩
  exact normTo_zpow_quotient L _ (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using linear_apply F L x)
    m d hd hdiv (card_pow_ne_one F d hd) _

omit φ Q hφ in
theorem unitary_norm_generator (m d : ℕ) (hm : 0 < m) (hd : 0 < d) (hdiv : d ∣ m) :
    (∀ x, x ∈ Subgroup.zpowers
      (normTo (inverseFrobenius F L) m d hdiv (unitaryGenerator L F m hm))) ∧
    orderOf (normTo (inverseFrobenius F L) m d hdiv (unitaryGenerator L F m hm)) =
      ((-(Nat.card F : ℤ)) ^ d - 1).natAbs ∧
    (normTo (inverseFrobenius F L) m d hdiv (unitaryGenerator L F m hm)).val =
      (unitaryGenerator L F m hm).val ^
        (((-(Nat.card F : ℤ)) ^ m - 1) / ((-(Nat.card F : ℤ)) ^ d - 1)) := by
  refine ⟨norm_generator_generates L _ _ _ m d hm hd hdiv _ (negative_card_pow_ne_neg_one F d),
    norm_generator_order L _ _ _ m d hm hd hdiv _ (negative_card_pow_ne_neg_one F d), ?_⟩
  exact normTo_zpow_quotient L _ (-(Nat.card F : ℤ)) (unitary_apply F L)
    m d hd hdiv (negative_card_pow_ne_one F d hd) _

end FiniteBase
end Feit.ScalarTorusGeneratorsR3
