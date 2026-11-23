import Feit.SourcePacketTwoColourR6
import Feit.FiniteSourceTwoColourTranslateR6
import Feit.FiniteSourceRootIntersectionR6
import Feit.SourceScalarCharacterSelftwistsR5

/-! The actual unequal-staircase canonical character has exactly
gcd(k,q-epsilon) distinct SL/SU constituents, each with multiplicity one.
Its determinant selftwists are precisely the same-psi scalars with c^k=1.
The already proved distinct-colour scalar-label criterion prevents colour
exchange; the count then uses actual root intersections and cyclic determinant
restriction. Original lambda, whole psi and GU embedding are retained.
There is no total eta multiplicity-one assumption, and k=1 is included. -/

noncomputable section
namespace Feit.SourceUnequalRestrictionCountR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open SourcePacketCriterionR6 SourcePacketTwoColourR6
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open NilpotentJordanBasisInputR3 FiniteSourceTwoColourTorusR6 OrdinaryUniformRootCosetR6
open ActualSourceScalarLabelsR5 FiniteTorusCharacterFourierR3 DeterminantTorusCharactersR5
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hbasis : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : LinearCharacterFormulaInput h hbasis hJordan)
  (hsep : LinearFormulaInjectivityInput h hbasis hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
  (hstable : Stable (scalarFrobenius F L) k lam)

include hsep hab in
theorem linear_selftwist_iff (c : fixedTorus (scalarFrobenius F L) 1) :
    (linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
      (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)).twist
        (linearLine F L (Fin (rank k a b)) (linearPairing F L p ψ 1 Nat.one_pos c)) =
      linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
        (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable) ↔ c.val ^ k = 1 :=
  (SourceScalarCharacterSelftwistsR5.linear_scalar_selftwist_iff
    h hbasis hJordan hGL hsep F L (rank k a b) (rank_pos ha hb) p ψ
      (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable) c).trans
    (FiniteSourceTwoColourTranslateR6.labels_scalar_fixed_iff F p ψ (scalarFrobenius F L)
      (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L)
      k h2kp lam hstable a b ha hb hab c)

include hsep hab in
theorem linear_restriction_card_and_multiplicity :
    Nat.card {theta : Irr (Matrix.SpecialLinearGroup (Fin (rank k a b)) F) //
      Irr.LiesAbove Matrix.SpecialLinearGroup.toGL theta
        (linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
          (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable))} =
        Nat.gcd k (Nat.card F - 1) ∧
    ∀ theta : Irr (Matrix.SpecialLinearGroup (Fin (rank k a b)) F),
      characterInnerProduct (theta : _ → ℂ)
        ((linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
          (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ∘
          Matrix.SpecialLinearGroup.toGL) = 0 ∨
      characterInnerProduct (theta : _ → ℂ)
        ((linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
          (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ∘
          Matrix.SpecialLinearGroup.toGL) = 1 := by
  have he : {c : fixedTorus (scalarFrobenius F L) 1 //
      linearScalarAction F L p ψ (rank k a b) c
        (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable) =
          linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable} ≃
      {c : fixedTorus (scalarFrobenius F L) 1 // c.val ^ k = 1} :=
    (Equiv.refl _).subtypeEquiv (fun c =>
      FiniteSourceTwoColourTranslateR6.labels_scalar_fixed_iff F p ψ (scalarFrobenius F L)
        (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L)
        k h2kp lam hstable a b ha hb hab c)
  refine ⟨?_, ?_⟩
  · exact (SourceScalarCharacterSelftwistsR5.linear_constituents_card
      h hbasis hJordan hGL hsep F L (rank k a b) (rank_pos ha hb) p ψ
        (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)).trans
      ((Nat.card_congr he).trans
        (FiniteSourceRootIntersectionR6.linear_rootIntersection_card L F p ψ k))
  · let : NeZero (rank k a b) := ⟨(rank_pos ha hb).ne'⟩
    intro theta
    exact LinearDeterminantRestrictionR4.pairing_zero_or_one F (Fin (rank k a b)) _ theta
end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hbasis hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hbasis hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
  (hstable : Stable (inverseFrobenius F L) k lam)

local instance : Finite (standardGU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

include hsep hab in
theorem unitary_selftwist_iff (c : fixedTorus (inverseFrobenius F L) 1) :
    (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)).twist
        (unitaryLine F K L hquad e (rank k a b) (unitaryPairing F L p ψ 1 Nat.one_pos c)) =
      unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
        (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable) ↔ c.val ^ k = 1 :=
  (SourceScalarCharacterSelftwistsR5.unitary_scalar_selftwist_iff
    h hbasis hJordan hGU hsep F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable) c).trans
    (FiniteSourceTwoColourTranslateR6.labels_scalar_fixed_iff F p ψ (inverseFrobenius F L)
      (-(Nat.card F : ℤ)) (unitary_power F L) (unitary_cast_zero F L)
      k h2kp lam hstable a b ha hb hab c)

include hsep hab in
theorem unitary_restriction_card_and_multiplicity :
    Nat.card {theta : Irr (standardSU F K hquad (rank k a b)) //
      Irr.LiesAbove (toGU F K hquad (rank k a b)) theta
        (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
          (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable))} =
        Nat.gcd k (Nat.card F + 1) ∧
    ∀ theta : Irr (standardSU F K hquad (rank k a b)),
      characterInnerProduct (theta : _ → ℂ)
        ((unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
          (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ∘
          toGU F K hquad (rank k a b)) = 0 ∨
      characterInnerProduct (theta : _ → ℂ)
        ((unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
          (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ∘
          toGU F K hquad (rank k a b)) = 1 := by
  have he : {c : fixedTorus (inverseFrobenius F L) 1 //
      unitaryScalarAction F L p ψ (rank k a b) c
        (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable) =
          unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable} ≃
      {c : fixedTorus (inverseFrobenius F L) 1 // c.val ^ k = 1} :=
    (Equiv.refl _).subtypeEquiv (fun c =>
      FiniteSourceTwoColourTranslateR6.labels_scalar_fixed_iff F p ψ (inverseFrobenius F L)
        (-(Nat.card F : ℤ)) (unitary_power F L) (unitary_cast_zero F L)
        k h2kp lam hstable a b ha hb hab c)
  refine ⟨?_, ?_⟩
  · exact (SourceScalarCharacterSelftwistsR5.unitary_constituents_card
      h hbasis hJordan hGU hsep F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
        (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)).trans
      ((Nat.card_congr he).trans
        (FiniteSourceRootIntersectionR6.unitary_rootIntersection_card L F p ψ k))
  · intro theta
    exact UnitaryDeterminantRestrictionR4.pairing_zero_or_one
      F K hquad (rank k a b) (rank_pos ha hb) _ theta
end Unitary

end Feit.SourceUnequalRestrictionCountR6
