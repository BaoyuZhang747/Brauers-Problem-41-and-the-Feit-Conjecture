import Feit.TypeA4PairFiniteCoefficientFixedR22
import Feit.TypeA4PairRootGeneratedFrobeniusPowersR22

/-! Finiteness of the SAME corrected-Frobenius fixed subgroup. The actual
coefficient-fixed positive word acquires a finite period from prime-field
descent. Every corrected-fixed matrix is then coefficient-fixed at that
period, and its entries lie in a finite polynomial root set. No exact word
order, finite-subfield existence or finite E8 identification is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairCorrectedFixedFiniteR22
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairRootGeneratedCoefficientsR21 TypeA4PairRootGeneratedFrobeniusR21
open TypeA4PairRootGeneratedFrobeniusPowersR22 TypeA4PairFiniteCoefficientFixedR22

attribute [local instance] rootFintype

variable (L : Type*) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]

include p in
theorem positiveLift_finite_period :
    ∃ d : ℕ, 0 < d ∧ positiveLiftInRootGroup L ^ d = 1 := by
  have hq : Nat.card (ZMod p) = p ^ 1 := by rw [Nat.card_zmod, pow_one]
  letI : Finite (coefficientFixed L p 1) :=
    finite_coefficientFixed p (ZMod.castHom (dvd_refl p) L) 1 hq
  let u : coefficientFixed L p 1 :=
    ⟨positiveLiftInRootGroup L, coefficientAut_positiveLift L _⟩
  obtain ⟨d, hd, hu⟩ := (isOfFinOrder_of_finite u).exists_pow_eq_one
  exact ⟨d, hd, congrArg Subtype.val hu⟩

theorem finite_coefficientFixed_positive (d : ℕ) (hd : 0 < d) :
    Finite (coefficientFixed L p d) := by
  have hs : Set.Finite {x : L | x ^ (p ^ d) = x} := by
    simpa only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, sub_eq_zero] using
      (Polynomial.finite_setOfPred_isRoot
        (FiniteField.X_pow_card_pow_sub_X_ne_zero L (Nat.ne_of_gt hd)
          (Fact.out : p.Prime).one_lt))
  letI : Fintype {x : L // x ^ (p ^ d) = x} := hs.fintype
  have hentry (u : coefficientFixed L p d) (a b : Index) :
      u.val.val.val a b ^ (p ^ d) = u.val.val.val a b := by
    have h := congrArg (fun z : rootGenerated L => z.val.val a b) u.property
    change iterateFrobeniusEquiv L p d (u.val.val.val a b) = u.val.val.val a b at h
    simpa only [iterateFrobeniusEquiv_def] using h
  apply Finite.of_injective
    (fun u : coefficientFixed L p d => fun a b : Index =>
      (⟨u.val.val.val a b, hentry u a b⟩ : {x : L // x ^ (p ^ d) = x}))
  intro u v h
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  ext a b
  exact congrArg Subtype.val (congrFun (congrFun h a) b)

def correctedFixed (n : ℕ) : Subgroup (rootGenerated L) :=
  (correctedRootFrobenius L p n).toMonoidHom.eqLocus (MonoidHom.id _)

theorem correctedFixed_le_coefficientFixed (n d : ℕ)
    (hd : positiveLiftInRootGroup L ^ d = 1) :
    correctedFixed L p n ≤ coefficientFixed L p d := by
  intro u hu
  have hfix : correctedRootFrobenius L p n u = u := hu
  have hpow : ∀ m : ℕ, (correctedRootFrobenius L p n ^ m) u = u := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', MulAut.mul_apply, ih, hfix]
  have hword : positiveLiftInRootGroup L ^ (n * d) = 1 := by
    rw [Nat.mul_comm n d, pow_mul, hd, one_pow]
  have h := correctedRootFrobenius_pow_apply L p n d u
  rw [hpow d, hword, inv_one, one_mul, mul_one] at h
  exact h.symm

theorem finite_correctedFixed (n : ℕ) : Finite (correctedFixed L p n) := by
  obtain ⟨d, hd, hword⟩ := positiveLift_finite_period L p
  letI : Finite (coefficientFixed L p d) := finite_coefficientFixed_positive L p d hd
  apply Finite.of_injective
    (fun u : correctedFixed L p n =>
      (⟨u.val, correctedFixed_le_coefficientFixed L p n d hword u.property⟩ :
        coefficientFixed L p d))
  intro u v h
  apply Subtype.ext
  exact congrArg (fun z : coefficientFixed L p d => z.val) h

end Feit.TypeA4PairCorrectedFixedFiniteR22
