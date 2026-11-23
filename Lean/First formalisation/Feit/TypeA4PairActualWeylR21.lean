import Feit.TypeA4PairRootDatumR21
import Feit.TypeA4PairPositiveWeylFrobeniusR21
import Feit.TypeA4PairPositiveLiftOrderR20
import Feit.ImportedLinearAlgebraRootSystemWeylGroupR14

/-! The checked reflection words define elements of the actual integral root
datum's Weyl group. Their lattice actions are the original quarter-turn and
positive lift. No lift, rational base or finite-group comparison is supplied. -/
noncomputable section
namespace Feit.TypeA4PairActualWeylR21
open TypeA4PairGlueLatticeR20 TypeA4PairRootDatumR21
open TypeA4PairE8ReflectionsR20 TypeA4PairQuarterTurnR20
open TypeA4PairQuarterTurnReflectionWordR20 TypeA4QuarterTurnWordCertificateR20
open TypeA4PairPositiveLiftR20 TypeA4PairPositiveLiftReflectionWordR20
open TypeA4PairPointFrobeniusR20

def weight : datum.weylGroup →* (glued ≃ₗ[ℤ] glued) :=
  (RootPairing.Equiv.weightHom datum).domRestrict datum.weylGroup

theorem weight_injective : Function.Injective weight := by
  intro x y h
  apply Subtype.ext
  exact RootPairing.Equiv.weightHom_injective datum h

def simpleWeyl (i : Fin 8) : datum.weylGroup :=
  RootPairing.weylGroup.ofIdx datum (basisRoot i)

theorem weight_simpleWeyl (i : Fin 8) : weight (simpleWeyl i) = simpleReflection i := by
  change (RootPairing.Equiv.reflection datum (basisRoot i)).weightEquiv = _
  rw [RootPairing.Equiv.reflection_weightEquiv, basisRoot_reflection]

/-- The same chronological word convention as the checked matrix certificate. -/
def wordWeyl (w : List (Fin 8)) : datum.weylGroup :=
  (w.reverse.map simpleWeyl).prod

theorem wordWeyl_cons (i : Fin 8) (w : List (Fin 8)) :
    wordWeyl (i :: w) = wordWeyl w * simpleWeyl i := by
  simp [wordWeyl, List.reverse_cons, List.map_append, List.prod_append]

theorem weight_wordWeyl (w : List (Fin 8)) : weight (wordWeyl w) = wordAction w := by
  induction w with
  | nil => simp [wordWeyl, wordAction]
  | cons i w ih =>
    rw [wordWeyl_cons, map_mul, ih, weight_simpleWeyl, wordAction_cons]

def quarterTurnWeyl : datum.weylGroup := wordWeyl reflectionWord

theorem weight_quarterTurnWeyl :
    weight quarterTurnWeyl = gluedQuarterTurn.toIntLinearEquiv := by
  rw [quarterTurnWeyl, weight_wordWeyl]
  apply LinearEquiv.ext
  intro x
  exact wordAction_reflectionWord x

def positiveWeyl : datum.weylGroup := quarterTurnWeyl * wordWeyl reversalWord

theorem weight_positiveWeyl :
    weight positiveWeyl = gluedPositiveLift.toIntLinearEquiv := by
  rw [positiveWeyl, map_mul, weight_quarterTurnWeyl, weight_wordWeyl]
  exact gluedPositiveLift_eq_word.symm

theorem quarterTurnWeyl_four : quarterTurnWeyl ^ 4 = 1 := by
  apply weight_injective
  rw [map_pow, map_one, weight_quarterTurnWeyl]
  apply LinearEquiv.ext
  intro x
  change (gluedQuarterTurn.toEquiv ^ 4) x = x
  rw [gluedQuarterTurn_four]
  rfl

theorem positiveWeyl_four : positiveWeyl ^ 4 = 1 := by
  apply weight_injective
  rw [map_pow, map_one, weight_positiveWeyl]
  exact TypeA4PairPositiveWeylFrobeniusR21.linear_four

theorem positiveWeyl_square_ne_one : positiveWeyl ^ 2 ≠ 1 := by
  intro h
  apply TypeA4PairPositiveLiftOrderR20.gluedPositiveLift_square_ne_one
  have hw := congrArg weight h
  rw [map_pow, map_one, weight_positiveWeyl] at hw
  apply Equiv.ext
  intro x
  have hx := congrArg (fun e : glued ≃ₗ[ℤ] glued => e x) hw
  change (gluedPositiveLift.toIntLinearEquiv ^ 2) x = x at hx
  rw [TypeA4PairPositiveWeylFrobeniusR21.linear_power_apply] at hx
  exact hx

theorem positiveWeyl_order : orderOf positiveWeyl = 4 := by
  have h : orderOf positiveWeyl = (2 : ℕ) ^ (1 + 1) :=
    orderOf_eq_prime_pow (p := 2) (n := 1)
      (by simpa using positiveWeyl_square_ne_one)
      (by simpa using positiveWeyl_four)
  simpa using h

/-- A power of the constructed Weyl element preserves the positive pair and
cancels Frobenius on the SAME order-five point. Finite-group attachment is open. -/
theorem exists_positive_weyl {K : Type*} [Field K]
    (t : glued →+ Additive Kˣ) (hroot : rootPair.comap glued.subtype ≤ t.ker)
    (horder : addOrderOf t = 5) (p f : ℕ) [Fact p.Prime] [CharP K p]
    (hp : orderOf (p : ZMod 5) = 4) (hf : 4 ∣ f) :
    ∃ w : datum.weylGroup,
      w ^ 4 = 1 ∧ orderOf w ∣ f ∧
      (∀ x : glued, PositivePairRoot x.val → PositivePairRoot (weight w x).val) ∧
      (∀ x : glued, frobeniusPoint K p t (weight w x) = t x) ∧
      (frobeniusPoint K p)^[f] t = t := by
  obtain ⟨n, hn, hfix⟩ :=
    TypeA4PairArbitraryPointFrobeniusR21.exists_positiveLift_frobenius_fixed
      t hroot horder p hp
  have hfour : (positiveWeyl ^ n) ^ 4 = 1 := by
    rw [← pow_mul, Nat.mul_comm n 4, pow_mul, positiveWeyl_four, one_pow]
  refine ⟨positiveWeyl ^ n, hfour, dvd_trans (orderOf_dvd_of_pow_eq_one hfour) hf,
    ?_, ?_, ?_⟩
  · intro x hx
    rw [map_pow, weight_positiveWeyl, TypeA4PairPositiveWeylFrobeniusR21.linear_power_value]
    exact positiveLift_power_positive n x.val hx
  · intro x
    rw [map_pow, weight_positiveWeyl, TypeA4PairPositiveWeylFrobeniusR21.linear_power_apply]
    exact hfix x
  · exact TypeA4PairPointRationalityR21.order_five_fixed K p f hp hf t horder

end Feit.TypeA4PairActualWeylR21
