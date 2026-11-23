import Feit.TypeA4PairGlueLatticeR20
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod

/-! A nonzero isotropic additive subgroup of the actual A4-pair discriminant
plane is one of its two isotropic lines. Only small finite field identities
are enumerated; no subgroup lattice is enumerated. The original integral
norm formula and nonzero image of the index-five overlattice remain precise
source attachments. The last theorem uses the retained root-pair kernel. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8A4OriginalIsotropicGlueR50
open A4PairDiscriminantGlueR19 TypeA4PairGlueLatticeR20

local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

def slopeLine (c : ZMod 5) : AddSubgroup Discriminant where
  carrier := {x | x.2 = c * x.1}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change x.2 + y.2 = c * (x.1 + y.1)
    rw [hx, hy, mul_add]
  neg_mem' := by
    intro x hx
    change -x.2 = c * -x.1
    rw [hx, mul_neg]

private theorem finite_isotropic_slopes :
    ∀ a b : ZMod 5, a ^ 2 + b ^ 2 = 0 → b = 2 * a ∨ b = 3 * a := by
  decide

private theorem finite_two_compatibility :
    ∀ a b d : ZMod 5, a ≠ 0 → b ^ 2 + d ^ 2 = 0 →
      (a + b) ^ 2 + (2 * a + d) ^ 2 = 0 → d = 2 * b := by
  decide

private theorem finite_three_compatibility :
    ∀ a b d : ZMod 5, a ≠ 0 → b ^ 2 + d ^ 2 = 0 →
      (a + b) ^ 2 + (3 * a + d) ^ 2 = 0 → d = 3 * b := by
  decide

private theorem first_ne_zero (c : ZMod 5) (x : Discriminant)
    (hx : x ≠ 0) (hline : x.2 = c * x.1) : x.1 ≠ 0 := by
  intro hzero
  apply hx
  apply Prod.ext
  · exact hzero
  · change x.2 = 0
    simpa only [hzero, mul_zero] using hline

/-- Every nonzero vector on a line generates it as an additive group. -/
theorem original_line_generated (c : ZMod 5) (x : Discriminant)
    (hx : x ≠ 0) (hline : x.2 = c * x.1) (y : Discriminant)
    (hy : y.2 = c * y.1) : ∃ n : ℕ, n • x = y := by
  have hx0 := first_ne_zero c x hx hline
  refine ⟨(y.1 / x.1).val, ?_⟩
  apply Prod.ext
  · change (y.1 / x.1).val • x.1 = y.1
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hx0]
  · change (y.1 / x.1).val • x.2 = y.2
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, hline, hy]
    calc
      _ = c * ((y.1 / x.1) * x.1) := by ring
      _ = c * y.1 := by rw [div_mul_cancel₀ _ hx0]

private theorem subgroup_eq_line (L : AddSubgroup Discriminant) (c : ZMod 5)
    (x : Discriminant) (hx : x ∈ L) (hx0 : x ≠ 0)
    (hline : x.2 = c * x.1) (hle : L ≤ slopeLine c) : L = slopeLine c := by
  apply le_antisymm hle
  intro y hy
  obtain ⟨n, hn⟩ := original_line_generated c x hx0 hline y hy
  rw [← hn]
  exact L.nsmul_mem hx n

/-- Isotropy and additive closure force one common slope, and nonzero
membership then gives the entire line. No desired line is supplied. -/
theorem original_isotropic_subgroup (L : AddSubgroup Discriminant) (hL : L ≠ ⊥)
    (hiso : ∀ x ∈ L, x.1 ^ 2 + x.2 ^ 2 = 0) :
    L = slopeLine 2 ∨ L = slopeLine 3 := by
  classical
  have hn : ∃ x : Discriminant, x ∈ L ∧ x ≠ 0 := by
    by_contra h
    apply hL
    apply (AddSubgroup.eq_bot_iff_forall L).mpr
    intro x hx
    by_contra hx0
    exact h ⟨x, hx, hx0⟩
  obtain ⟨x, hx, hx0⟩ := hn
  rcases finite_isotropic_slopes x.1 x.2 (hiso x hx) with htwo | hthree
  · left
    apply subgroup_eq_line L 2 x hx hx0 htwo
    intro y hy
    apply finite_two_compatibility x.1 y.1 y.2 (first_ne_zero 2 x hx0 htwo)
      (hiso y hy)
    have hs := hiso (x + y) (L.add_mem hx hy)
    change (x.1 + y.1) ^ 2 + (x.2 + y.2) ^ 2 = 0 at hs
    simpa only [htwo] using hs
  · right
    apply subgroup_eq_line L 3 x hx hx0 hthree
    intro y hy
    apply finite_three_compatibility x.1 y.1 y.2 (first_ne_zero 3 x hx0 hthree)
      (hiso y hy)
    have hs := hiso (x + y) (L.add_mem hx hy)
    change (x.1 + y.1) ^ 2 + (x.2 + y.2) ^ 2 = 0 at hs
    simpa only [hthree] using hs

/-- The same original lattice is the preimage of its derived discriminant
line. The primitive norm-to-discriminant and nonzero-image inputs stay explicit. -/
theorem original_lattice_preimage (L : AddSubgroup WeightPair)
    (hroot : rootPair ≤ L) (hne : L.map pairDiscriminant ≠ ⊥)
    (hiso : ∀ x ∈ L, (pairDiscriminant x).1 ^ 2 + (pairDiscriminant x).2 ^ 2 = 0) :
    L = (slopeLine 2).comap pairDiscriminant ∨
      L = (slopeLine 3).comap pairDiscriminant := by
  have hmap : ∀ y ∈ L.map pairDiscriminant, y.1 ^ 2 + y.2 ^ 2 = 0 := by
    rintro y ⟨x, hx, rfl⟩
    exact hiso x hx
  have hker : pairDiscriminant.ker ≤ L := by
    rw [← rootPair_eq_kernel]
    exact hroot
  have hpre : (L.map pairDiscriminant).comap pairDiscriminant = L :=
    AddSubgroup.comap_map_eq_self hker
  rcases original_isotropic_subgroup (L.map pairDiscriminant) hne hmap with h | h
  · left
    exact hpre.symm.trans (congrArg (fun U => U.comap pairDiscriminant) h)
  · right
    exact hpre.symm.trans (congrArg (fun U => U.comap pairDiscriminant) h)

set_option pp.maxSteps 20000 in
#check slopeLine
set_option pp.maxSteps 20000 in
#check original_line_generated
set_option pp.maxSteps 20000 in
#check original_isotropic_subgroup
set_option pp.maxSteps 20000 in
#check original_lattice_preimage
end Feit.E8A4OriginalIsotropicGlueR50
