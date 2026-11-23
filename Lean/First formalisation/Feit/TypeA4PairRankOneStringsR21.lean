import Feit.TypeA4PairRootStringsR21

/-! Rank-one strings in the SAME norm-two root set. The actual positive form
gives the five possible integral pairings and characterizes their extremes.
Root addition and the corresponding reflection labels are derived, without
a root-sign convention, finite-group model or opposite-root matrix law. -/
noncomputable section
namespace Feit.TypeA4PairRankOneStringsR21
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21 TypeA4PairRootStringsR21

theorem pairing_self_nonneg (x : glued) : 0 ≤ pairingHom x x := by
  have h : (0 : ℚ) ≤ (pairingHom x x : ℚ) := by
    rw [pairingHom_cast]
    exact pairForm_nonneg x.val
  exact_mod_cast h

theorem pairing_self_zero_iff (x : glued) : pairingHom x x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hq : pairForm x.val x.val = 0 := by
      change formHom x x = 0
      rw [← pairingHom_cast, hx, Int.cast_zero]
    exact Subtype.ext ((pairForm_eq_zero_iff _).mp hq)
  · rintro rfl
    exact map_zero _

theorem pairing_sub_left (x y z : glued) :
    pairingHom (x - y) z = pairingHom x z - pairingHom y z := by
  rw [pairingHom_symmetric (x - y) z, map_sub,
    pairingHom_symmetric z x, pairingHom_symmetric z y]

theorem pairing_sub_self (x y : glued) :
    pairingHom (x - y) (x - y) =
      pairingHom x x - 2 * pairingHom x y + pairingHom y y := by
  rw [map_sub, pairing_sub_left, pairing_sub_left, pairingHom_symmetric y x]
  ring

theorem pairing_bounds (r s : Root) :
    -2 ≤ pairingHom r.val s.val ∧ pairingHom r.val s.val ≤ 2 := by
  have ha := pairing_self_nonneg (r.val + s.val)
  have hs := pairing_self_nonneg (r.val - s.val)
  rw [pairing_add_self, root_pairing_self, root_pairing_self] at ha
  rw [pairing_sub_self, root_pairing_self, root_pairing_self] at hs
  omega

theorem pairing_cases (r s : Root) :
    pairingHom r.val s.val = -2 ∨ pairingHom r.val s.val = -1 ∨
      pairingHom r.val s.val = 0 ∨ pairingHom r.val s.val = 1 ∨
        pairingHom r.val s.val = 2 := by
  have h := pairing_bounds r s
  omega

theorem pairing_two_iff (r s : Root) : pairingHom r.val s.val = 2 ↔ s = r := by
  constructor
  · intro h
    have hz : pairingHom (r.val - s.val) (r.val - s.val) = 0 := by
      rw [pairing_sub_self, root_pairing_self, root_pairing_self, h]
      norm_num
    exact (Subtype.ext (sub_eq_zero.mp ((pairing_self_zero_iff _).mp hz))).symm
  · rintro rfl
    exact root_pairing_self _

theorem pairing_neg_two_iff (r s : Root) :
    pairingHom r.val s.val = -2 ↔ s = negative r := by
  constructor
  · intro h
    have hz : pairingHom (r.val + s.val) (r.val + s.val) = 0 := by
      rw [pairing_add_self, root_pairing_self, root_pairing_self, h]
      norm_num
    have hsum := (pairing_self_zero_iff _).mp hz
    have hs : r.val + s.val = r.val + (-r.val) := by rw [hsum, add_neg_cancel]
    exact Subtype.ext ((add_left_cancel hs).trans (negative_val r).symm)
  · rintro rfl
    rw [negative_val, map_neg, root_pairing_self]

theorem add_norm_two_iff (r s : Root) :
    pairForm (r.val + s.val).val (r.val + s.val).val = 2 ↔
      pairingHom r.val s.val = -1 := by
  constructor
  · intro h
    have hp := pairingHom_self (r.val + s.val) h
    rw [pairing_add_self, root_pairing_self, root_pairing_self] at hp
    omega
  · intro h
    change formHom (r.val + s.val) (r.val + s.val) = 2
    rw [← pairingHom_cast, pairing_add_self, root_pairing_self, root_pairing_self, h]
    norm_num

theorem exists_add_root_iff (r s : Root) :
    (∃ t : Root, t.val = r.val + s.val) ↔ pairingHom r.val s.val = -1 := by
  constructor
  · rintro ⟨t, ht⟩
    exact root_add_pairing r s t ht
  · intro h
    exact ⟨⟨r.val + s.val, (add_norm_two_iff r s).mpr h⟩, rfl⟩

def addRoot (r s : Root) (h : pairingHom r.val s.val = -1) : Root :=
  ⟨r.val + s.val, (add_norm_two_iff r s).mpr h⟩

theorem addRoot_val (r s : Root) (h : pairingHom r.val s.val = -1) :
    (addRoot r s h).val = r.val + s.val := rfl

theorem reflection_of_pairing_neg_one (r s : Root)
    (h : pairingHom r.val s.val = -1) : reflectionPerm r s = addRoot r s h := by
  apply Subtype.ext
  change s.val - pairingHom r.val s.val • r.val = r.val + s.val
  rw [h, neg_one_zsmul, sub_neg_eq_add, add_comm]

theorem reflection_of_pairing_zero (r s : Root)
    (h : pairingHom r.val s.val = 0) : reflectionPerm r s = s := by
  apply Subtype.ext
  change s.val - pairingHom r.val s.val • r.val = s.val
  rw [h, zero_zsmul, sub_zero]

end Feit.TypeA4PairRankOneStringsR21
