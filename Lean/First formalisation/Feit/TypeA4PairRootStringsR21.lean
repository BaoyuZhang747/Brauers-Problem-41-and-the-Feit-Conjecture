import Feit.TypeA4PairRootDatumR21

/-! Short root strings on the same norm-two glued lattice. These exclude
ordinary two-step raising chains and isolate the exceptional opposite-root
string needed for integral divided-square root matrices. No root enumeration,
Chevalley relation or group identification is assumed. -/
noncomputable section
namespace Feit.TypeA4PairRootStringsR21
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21

theorem root_pairing_self (r : Root) : pairingHom r.val r.val = 2 :=
  pairingHom_self r.val r.property

theorem root_ne_zero (r : Root) : r.val ≠ 0 := by
  intro h
  have hr := root_pairing_self r
  rw [h, map_zero] at hr
  norm_num at hr

def negative (r : Root) : Root := reflectionPerm r r

theorem negative_val (r : Root) : (negative r).val = -r.val :=
  reflection_self r.val r.property

theorem negative_ne (r : Root) : negative r ≠ r := by
  intro h
  have hv : -r.val = r.val := (negative_val r).symm.trans (congrArg Subtype.val h)
  have hp := congrArg (pairingHom r.val) hv
  rw [map_neg, root_pairing_self] at hp
  norm_num at hp

theorem pairing_add_left (x y z : glued) :
    pairingHom (x + y) z = pairingHom x z + pairingHom y z := by
  rw [pairingHom_symmetric (x + y) z, map_add,
    pairingHom_symmetric z x, pairingHom_symmetric z y]

theorem pairing_add_self (x y : glued) :
    pairingHom (x + y) (x + y) =
      pairingHom x x + 2 * pairingHom x y + pairingHom y y := by
  rw [map_add, pairing_add_left, pairing_add_left, pairingHom_symmetric y x]
  ring

theorem root_not_double (r s : Root) : s.val ≠ r.val + r.val := by
  intro h
  have hs := root_pairing_self s
  rw [h, pairing_add_self, root_pairing_self] at hs
  norm_num at hs

theorem root_add_pairing (r s t : Root) (ht : t.val = r.val + s.val) :
    pairingHom r.val s.val = -1 := by
  have h := root_pairing_self t
  rw [ht, pairing_add_self, root_pairing_self r, root_pairing_self s] at h
  omega

theorem no_two_raising_steps (r s t u : Root)
    (ht : t.val = r.val + s.val) : u.val ≠ r.val + t.val := by
  intro hu
  have hst := root_add_pairing r s t ht
  have htu := root_add_pairing r t u hu
  rw [ht, map_add, root_pairing_self r, hst] at htu
  norm_num at htu

theorem no_shift_to_negative (r s : Root) :
    (negative r).val ≠ r.val + s.val := by
  intro h
  have hrs := root_add_pairing r s (negative r) h
  have hp := congrArg (pairingHom r.val) h
  rw [negative_val, map_neg, root_pairing_self r, map_add,
    root_pairing_self r, hrs] at hp
  norm_num at hp

theorem no_shift_from_negative (r s : Root) :
    s.val ≠ r.val + (negative r).val := by
  rw [negative_val, add_neg_cancel]
  exact root_ne_zero s

theorem raising_target_ne (r s t : Root) (ht : t.val = r.val + s.val) : t ≠ r := by
  intro h
  subst t
  have hs : s.val = 0 := by
    have h' : r.val + s.val = r.val + 0 := by simpa only [add_zero] using ht.symm
    exact add_left_cancel h'
  exact root_ne_zero s hs

end Feit.TypeA4PairRootStringsR21
