import Feit.E8A4OriginalIntegralGlueR50

/-! The same original self-dual lattice cannot have zero discriminant
image. Every weight pairs integrally with the root pair, by the retained
centered-coordinate form. This removes a supplied nonzero-image or index
outcome. Original E8 self-duality and the same form/root embedding remain
precise established source inputs. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.E8A4OriginalSelfDualGlueR50
open TypeADiagonalLatticesR8 TypeA4LatticeDiscriminantR20
open TypeA4LatticeRationalFormR20 TypeA4PairGlueLatticeR20
open TypeA4PairGlueFormR20 E8A4OriginalIsotropicGlueR50

private theorem weight_root_integral (x : Character (Fin 5))
    (y : Cocharacter (Fin 5)) : ∃ z : ℤ, form x (rootInclusion y) = (z : ℚ) := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (constant (Fin 5)).range x
  refine ⟨∑ i, a i * y.val i, ?_⟩
  change form (classOf (Fin 5) a) (classOf (Fin 5) y.val) = _
  rw [form_classOf]
  have hyZ : ∑ i, y.val i = 0 := y.property
  have hy : ∑ i, (y.val i : ℚ) = 0 := by
    exact_mod_cast hyZ
  rw [hy, mul_zero, zero_div, sub_zero]
  simp only [Int.cast_sum, Int.cast_mul]

theorem original_weight_root_pair_integral (x y : WeightPair) (hy : y ∈ rootPair) :
    ∃ z : ℤ, pairForm x y = (z : ℚ) := by
  change y.1 ∈ rootInclusion.range ∧ y.2 ∈ rootInclusion.range at hy
  rcases hy with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  obtain ⟨u, hu⟩ := weight_root_integral x.1 a
  obtain ⟨v, hv⟩ := weight_root_integral x.2 b
  refine ⟨u + v, ?_⟩
  change form x.1 y.1 + form x.2 y.2 = ((u + v : ℤ) : ℚ)
  rw [← ha, ← hb, hu, hv, Int.cast_add]

/-- The dual-lattice inclusion alone forces a nonzero original image. -/
theorem original_self_dual_image_ne_bot (L : AddSubgroup WeightPair)
    (hdual : ∀ x : WeightPair,
      (∀ y ∈ L, ∃ z : ℤ, pairForm x y = (z : ℚ)) → x ∈ L) :
    L.map pairDiscriminant ≠ ⊥ := by
  intro hzero
  have hsub : L ≤ rootPair := by
    intro x hx
    have hm : pairDiscriminant x ∈ L.map pairDiscriminant := ⟨x, hx, rfl⟩
    rw [hzero] at hm
    rw [rootPair_eq_kernel]
    exact (AddSubgroup.mem_bot).mp hm
  obtain ⟨x, hx⟩ := pairDiscriminant_surjective (1, 0)
  have hxL : x ∈ L := hdual x (fun y hy =>
    original_weight_root_pair_integral x y (hsub hy))
  have hz : pairDiscriminant x = 0 := by
    have hm := hsub hxL
    rw [rootPair_eq_kernel] at hm
    exact hm
  have hbad : (1 : ZMod 5) = 0 := congrArg Prod.fst (hx.symm.trans hz)
  exact (by decide : (1 : ZMod 5) ≠ 0) hbad

/-- The actual self-dual form and root inclusion derive the two glue cases. -/
theorem original_self_dual_lattice_preimage (L : AddSubgroup WeightPair)
    (hroot : rootPair ≤ L)
    (hself : ∀ x : WeightPair,
      x ∈ L ↔ ∀ y ∈ L, ∃ z : ℤ, pairForm x y = (z : ℚ)) :
    L = (slopeLine 2).comap pairDiscriminant ∨
      L = (slopeLine 3).comap pairDiscriminant := by
  apply E8A4OriginalIntegralGlueR50.original_integral_lattice_preimage L hroot
    (original_self_dual_image_ne_bot L (fun x => (hself x).mpr))
  intro x hx
  exact (hself x).mp hx x hx

set_option pp.maxSteps 20000 in
#check original_weight_root_pair_integral
set_option pp.maxSteps 20000 in
#check original_self_dual_image_ne_bot
set_option pp.maxSteps 20000 in
#check original_self_dual_lattice_preimage
end Feit.E8A4OriginalSelfDualGlueR50
