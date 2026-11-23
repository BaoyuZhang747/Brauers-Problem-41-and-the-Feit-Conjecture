import Feit.ConductorWidthWeilSimilitude

/-! Transport the literal two roots of unity from an odd-characteristic
field to complex units, preserving their signs and multiplication. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidth

theorem neg_one_ne_one_of_two_ne_zero {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) : (-1 : K) ≠ 1 := by
  intro h
  apply h2
  linear_combination -h

def quadraticSign {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    rootsOfUnity 2 K →* ℂˣ where
  toFun z := if (z.val : K) = 1 then 1 else -1
  map_one' := by simp
  map_mul' z w := by
    have hz : (z.val : K) = 1 ∨ (z.val : K) = -1 :=
      sq_eq_one_iff.mp ((mem_rootsOfUnity' 2 z.val).mp z.property)
    have hw : (w.val : K) = 1 ∨ (w.val : K) = -1 :=
      sq_eq_one_iff.mp ((mem_rootsOfUnity' 2 w.val).mp w.property)
    change (if (z.val : K) * (w.val : K) = 1 then (1 : ℂˣ) else -1) =
      (if (z.val : K) = 1 then 1 else -1) * (if (w.val : K) = 1 then 1 else -1)
    rcases hz with hz | hz <;> rcases hw with hw | hw <;>
      simp [hz, hw, neg_one_ne_one_of_two_ne_zero h2]

theorem quadraticSign_apply {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (z : rootsOfUnity 2 K) :
    (quadraticSign h2 z : ℂ) = if (z.val : K) = 1 then 1 else -1 := by
  by_cases hz : (z.val : K) = 1
  · simp only [quadraticSign, MonoidHom.coe_mk, OneHom.coe_mk, if_pos hz, Units.val_one]
  · simp only [quadraticSign, MonoidHom.coe_mk, OneHom.coe_mk, if_neg hz,
      Units.val_neg, Units.val_one]

theorem quadraticSign_eq_one_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (z : rootsOfUnity 2 K) : quadraticSign h2 z = 1 ↔ (z.val : K) = 1 := by
  change (if (z.val : K) = 1 then (1 : ℂˣ) else -1) = 1 ↔ _
  by_cases hz : (z.val : K) = 1
  · rw [if_pos hz]
    exact ⟨fun _ => hz, fun _ => rfl⟩
  · rw [if_neg hz]
    constructor
    · intro he
      have h := congrArg Units.val he
      norm_num at h
    · intro he
      exact False.elim (hz he)

theorem quadraticSign_sq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (z : rootsOfUnity 2 K) : (quadraticSign h2 z) ^ 2 = 1 := by
  change (if (z.val : K) = 1 then (1 : ℂˣ) else -1) ^ 2 = 1
  split_ifs <;> simp

end Feit.ConductorWidth
