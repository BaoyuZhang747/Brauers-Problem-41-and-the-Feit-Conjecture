import Feit.ConductorWidthInvolutions
import Feit.ConductorWidthMonomialCRT
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-! The actual square-one units at an odd prime power are precisely the
two signs. The proof reuses Mathlib's cyclicity theorem for unit groups. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidth.Thiel
open Monomial

theorem odd_primePower_gt_two {n : ℕ} (hn : IsPrimePow n) (ho : Odd n) : 2 < n := by
  have h0 := hn.ne_zero
  have h1 := hn.ne_one
  have h2 : n ≠ 2 := by intro h; subst n; obtain ⟨k, hk⟩ := ho; omega
  omega

theorem odd_primePower_units_cyclic {n : ℕ} (hn : IsPrimePow n) (ho : Odd n) :
    IsCyclic (ZMod n)ˣ := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hn
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    have hodd := (Nat.odd_pow_iff hk.ne').mp ho
    obtain ⟨j, hj⟩ := hodd
    omega
  exact ZMod.isCyclic_units_of_prime_pow p hp hp2 k

theorem unit_neg_one_ne_one {n : ℕ} (hn : IsPrimePow n) (ho : Odd n) :
    (-1 : (ZMod n)ˣ) ≠ 1 := by
  letI : Fact (2 < n) := ⟨odd_primePower_gt_two hn ho⟩
  intro he
  exact ZMod.neg_one_ne_one (congrArg Units.val he)

theorem unit_square_eq_one_cases {n : ℕ} (hn : IsPrimePow n) (ho : Odd n)
    (a : (ZMod n)ˣ) (ha : a ^ 2 = 1) : a = 1 ∨ a = -1 := by
  letI : NeZero n := ⟨hn.ne_zero⟩
  letI : IsCyclic (ZMod n)ˣ := odd_primePower_units_cyclic hn ho
  let roots : Finset (ZMod n)ˣ := Finset.univ.filter (fun u => u ^ 2 = 1)
  have hsub : ({1, -1} : Finset (ZMod n)ˣ) ⊆ roots := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> simp [roots]
  have hcard : roots.card ≤ ({1, -1} : Finset (ZMod n)ˣ).card := by
    have h := IsCyclic.card_pow_eq_one_le (α := (ZMod n)ˣ) (n := 2) (by omega)
    simpa [roots, unit_neg_one_ne_one hn ho, Ne.symm (unit_neg_one_ne_one hn ho)] using h
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have ham : a ∈ ({1, -1} : Finset (ZMod n)ˣ) := by rw [heq]; simp [roots, ha]
  simpa only [Finset.mem_insert, Finset.mem_singleton] using ham

def negativeSign : QuadraticSigns := ⟨-1, by change (-1 : ℂˣ) ^ 2 = 1; simp⟩

theorem negativeSign_ne_one : negativeSign ≠ 1 := by
  intro h
  have he := congrArg (fun z : QuadraticSigns => (z.val : ℂ)) h
  norm_num [negativeSign] at he

@[simp] theorem negativeSign_mul : negativeSign * negativeSign = 1 := by
  apply Subtype.ext
  change (-1 : ℂˣ) * -1 = 1
  simp

theorem quadraticSigns_cases (z : QuadraticSigns) : z = 1 ∨ z = negativeSign := by
  have hz : (z.val : ℂ) ^ 2 = 1 := (mem_rootsOfUnity' 2 z.val).mp z.property
  rcases sq_eq_one_iff.mp hz with h | h
  · exact Or.inl (rootsOfUnity.coe_injective h)
  · exact Or.inr (rootsOfUnity.coe_injective h)

def localSign {n : ℕ} (hn : IsPrimePow n) (ho : Odd n) :
    twoTorsion (ZMod n)ˣ →* QuadraticSigns where
  toFun a := if (a : (ZMod n)ˣ) = 1 then 1 else negativeSign
  map_one' := by simp
  map_mul' a b := by
    have ha := unit_square_eq_one_cases hn ho a.val a.property
    have hb := unit_square_eq_one_cases hn ho b.val b.property
    change (if (a : (ZMod n)ˣ) * (b : (ZMod n)ˣ) = 1 then (1 : QuadraticSigns) else negativeSign) =
      (if (a : (ZMod n)ˣ) = 1 then 1 else negativeSign) *
        (if (b : (ZMod n)ˣ) = 1 then 1 else negativeSign)
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      simp [ha, hb, unit_neg_one_ne_one hn ho]

theorem localSign_eq_one_iff {n : ℕ} (hn : IsPrimePow n) (ho : Odd n)
    (a : twoTorsion (ZMod n)ˣ) : localSign hn ho a = 1 ↔ (a : (ZMod n)ˣ) = 1 := by
  change (if (a : (ZMod n)ˣ) = 1 then (1 : QuadraticSigns) else negativeSign) = 1 ↔ _
  simp only [ite_eq_left_iff, negativeSign_ne_one, imp_false, not_not]

theorem localSign_bijective {n : ℕ} (hn : IsPrimePow n) (ho : Odd n) :
    Function.Bijective (localSign hn ho) := by
  constructor
  · intro a b hab
    have ha := unit_square_eq_one_cases hn ho a.val a.property
    have hb := unit_square_eq_one_cases hn ho b.val b.property
    have he : (a.val = 1) ↔ (b.val = 1) := by
      rw [← localSign_eq_one_iff hn ho a, ← localSign_eq_one_iff hn ho b, hab]
    apply Subtype.ext
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      simp_all [unit_neg_one_ne_one hn ho]
  · intro z
    rcases quadraticSigns_cases z with rfl | rfl
    · exact ⟨1, map_one _⟩
    · refine ⟨⟨-1, by change (-1 : (ZMod n)ˣ) ^ 2 = 1; simp⟩, ?_⟩
      change (if (-1 : (ZMod n)ˣ) = 1 then (1 : QuadraticSigns) else negativeSign) = negativeSign
      rw [if_neg (unit_neg_one_ne_one hn ho)]

def localSignEquiv {n : ℕ} (hn : IsPrimePow n) (ho : Odd n) :
    twoTorsion (ZMod n)ˣ ≃* QuadraticSigns :=
  MulEquiv.ofBijective (localSign hn ho) (localSign_bijective hn ho)

end Feit.ConductorWidth.Thiel
