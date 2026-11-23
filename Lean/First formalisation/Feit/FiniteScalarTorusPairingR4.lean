import Feit.ScalarTorusPairingR4

/-! Actual split and inverse-q torus pairings. Every root, generator,
faithfulness and norm-surjectivity premise of the generic construction
is discharged here. The result remains a finite common-level choice. -/

noncomputable section
namespace Feit.FiniteScalarTorusPairingR4
open FiniteTorusCharacterFourierR3 ScalarTorusNormDivisorsR3 ScalarTorusNormR3
open ScalarTorusCardinalityR3 DivisorTorusPairingR4 ScalarTorusPairingR4
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteFrobeniusPowerTransformR3

variable (F L : Type*) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]

private theorem linear_not_neg_one (d : ℕ) : (Nat.card F : ℤ)^d ≠ -1 := by
  have h : 0 ≤ (Nat.card F : ℤ)^d := pow_nonneg (by positivity) _
  omega

def linearPairing (M : ℕ) (hM : 0 < M) (d : ℕ) (hd : 0 < d) (hdM : d ∣ M) :
    fixedTorus (scalarFrobenius F L) d ≃*
      (fixedTorus (scalarFrobenius F L) d →* ℂˣ) :=
  pairing L _ (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using linear_apply F L x) M hM
    (by simpa only [Int.cast_natCast] using card_cast_zero L F)
    d hd hdM (linear_not_neg_one F d)

def unitaryPairing (M : ℕ) (hM : 0 < M) (d : ℕ) (hd : 0 < d) (hdM : d ∣ M) :
    fixedTorus (inverseFrobenius F L) d ≃*
      (fixedTorus (inverseFrobenius F L) d →* ℂˣ) :=
  pairing L _ (-(Nat.card F : ℤ)) (unitary_apply F L) M hM
    (by simpa only [Int.cast_neg, Int.cast_natCast, neg_eq_zero] using card_cast_zero L F)
    d hd hdM (negative_card_pow_ne_neg_one F d)

theorem linear_norm_compat (M : ℕ) (hM : 0 < M) (m d : ℕ)
    (hm : 0 < m) (hd : 0 < d) (hdm : d ∣ m) (hmM : m ∣ M)
    (a : fixedTorus (scalarFrobenius F L) d) :
    linearPairing F L M hM m hm hmM (inclusion _ d m hdm a) =
      (linearPairing F L M hM d hd (dvd_trans hdm hmM) a).comp
        (normTo (scalarFrobenius F L) m d hdm) :=
  pairing_norm_compat L _ _ _ M hM _ m d hm hd hdm hmM _ _ a

theorem unitary_norm_compat (M : ℕ) (hM : 0 < M) (m d : ℕ)
    (hm : 0 < m) (hd : 0 < d) (hdm : d ∣ m) (hmM : m ∣ M)
    (a : fixedTorus (inverseFrobenius F L) d) :
    unitaryPairing F L M hM m hm hmM (inclusion _ d m hdm a) =
      (unitaryPairing F L M hM d hd (dvd_trans hdm hmM) a).comp
        (normTo (inverseFrobenius F L) m d hdm) :=
  pairing_norm_compat L _ _ _ M hM _ m d hm hd hdm hmM _ _ a

end Feit.FiniteScalarTorusPairingR4
