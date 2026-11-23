import Feit.E8A4RestrictedPositiveSupportR58
import Feit.TypeA4PairPositiveLiftR20
import Feit.TypeA4PairGlueFormR20

/-! Literal adjacent-root pairings and positive-turn labels in the original
A4 weight pair. These calculations bind to the accepted natural centered
coordinates. They neither choose a Carter family nor identify an arbitrary
Weyl action. The actual original coroot normalization and the residue choice
of the same positive normalizer remain explicit at the caller. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators Classical
namespace Feit.E8A4AdjacentCoordinatesR58
open TypeADiagonalLatticesR8 TypeA4LatticeRationalFormR20
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4PairPositiveLiftR20 E8A4RestrictedPositiveSupportR58

def integralAdjacent : Label → WeightPair
  | .inl i => (root (Fin 5) i.castSucc i.succ, 0)
  | .inr i => (0, root (Fin 5) i.castSucc i.succ)

def cartanEntry : Label → Label → ℚ
  | .inl i, .inl j =>
    if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0
  | .inr i, .inr j =>
    if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0
  | _, _ => 0

def labelTurn : Equiv.Perm Label where
  toFun
    | .inl i => .inr i.rev
    | .inr i => .inl i
  invFun
    | .inl i => .inr i
    | .inr i => .inl i.rev
  left_inv i := by cases i <;> simp only [Fin.rev_rev]
  right_inv i := by cases i <;> simp only [Fin.rev_rev]

private theorem form_adjacent (i j : Fin 4) :
    form (root (Fin 5) i.castSucc i.succ) (root (Fin 5) j.castSucc j.succ) =
      if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0 := by
  change form (classOf (Fin 5) (Pi.single i.castSucc 1 - Pi.single i.succ 1))
    (classOf (Fin 5) (Pi.single j.castSucc 1 - Pi.single j.succ 1)) = _
  rw [form_classOf]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.sum_univ_succ, Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Fin.val_succ] <;>
    norm_num

/-- The same original integral adjacent roots give the literal A4-pair entries. -/
theorem integral_adjacent_pairing (i j : Label) :
    pairForm (integralAdjacent i) (integralAdjacent j) = cartanEntry i j := by
  cases i with
  | inl i =>
    cases j with
    | inl j => simpa [integralAdjacent, cartanEntry, pairForm] using form_adjacent i j
    | inr j => simp [integralAdjacent, cartanEntry, pairForm]
  | inr i =>
    cases j with
    | inl j => simp [integralAdjacent, cartanEntry, pairForm]
    | inr j => simpa [integralAdjacent, cartanEntry, pairForm] using form_adjacent i j

private theorem positive_lift_root (i : Label) :
    positiveLift (integralAdjacent i) = integralAdjacent (labelTurn i) := by
  cases i with
  | inl i => exact positiveLift_simple_left i
  | inr i => exact positiveLift_simple_right i

/-- All powers use the SAME positive lift and literal label turn. In
particular e=1 and e=3 retain the two original residue orientations. -/
theorem positive_lift_power_root (e : ℕ) (i : Label) :
    (positiveLift.toEquiv ^ e) (integralAdjacent i) =
      integralAdjacent ((labelTurn ^ e) i) := by
  induction e generalizing i with
  | zero => rfl
  | succ e ih =>
    rw [pow_succ, pow_succ]
    change (positiveLift.toEquiv ^ e) (positiveLift (integralAdjacent i)) =
      integralAdjacent ((labelTurn ^ e) (labelTurn i))
    rw [positive_lift_root, ih]

end Feit.E8A4AdjacentCoordinatesR58
