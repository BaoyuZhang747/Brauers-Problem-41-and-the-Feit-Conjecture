import Feit.TypeA4PairPositiveLiftR20

/-! The same positive lift has exact order four. Its square cannot be
the identity because its actual surjective quotient action already has
nonidentity square. No new lattice element or order hypothesis is supplied. -/
noncomputable section
namespace Feit.TypeA4PairPositiveLiftOrderR20
open TypeA4PairGlueLatticeR20 TypeA4PairPositiveLiftR20
open TypeA4PairQuotientQuarterTurnR20

theorem gluedPositiveLift_square_ne_one :
    gluedPositiveLift.toEquiv ^ 2 ≠ 1 := by
  intro h
  apply quotientQuarterTurn_square_ne_one
  apply Equiv.ext
  intro q
  obtain ⟨x, rfl⟩ :=
    QuotientAddGroup.mk'_surjective (rootPair.comap glued.subtype) q
  change quotientQuarterTurn (quotientQuarterTurn
      (QuotientAddGroup.mk' (rootPair.comap glued.subtype) x)) =
    QuotientAddGroup.mk' (rootPair.comap glued.subtype) x
  rw [quotientQuarterTurn_positive_mk, quotientQuarterTurn_positive_mk]
  have hx := Equiv.congr_fun h x
  change gluedPositiveLift (gluedPositiveLift x) = x at hx
  rw [hx]

theorem gluedPositiveLift_order : orderOf gluedPositiveLift.toEquiv = 4 := by
  have h : orderOf gluedPositiveLift.toEquiv = (2 : ℕ) ^ (1 + 1) :=
    orderOf_eq_prime_pow (p := 2) (n := 1)
      (by simpa using gluedPositiveLift_square_ne_one)
      (by simpa using gluedPositiveLift_four)
  simpa using h

theorem positiveLift_square_ne_one : positiveLift.toEquiv ^ 2 ≠ 1 := by
  intro h
  apply gluedPositiveLift_square_ne_one
  apply Equiv.ext
  intro x
  apply Subtype.ext
  change positiveLift (positiveLift x.val) = x.val
  exact Equiv.congr_fun h x.val

theorem positiveLift_order : orderOf positiveLift.toEquiv = 4 := by
  have h : orderOf positiveLift.toEquiv = (2 : ℕ) ^ (1 + 1) :=
    orderOf_eq_prime_pow (p := 2) (n := 1)
      (by simpa using positiveLift_square_ne_one)
      (by simpa using positiveLift_four)
  simpa using h

end Feit.TypeA4PairPositiveLiftOrderR20
