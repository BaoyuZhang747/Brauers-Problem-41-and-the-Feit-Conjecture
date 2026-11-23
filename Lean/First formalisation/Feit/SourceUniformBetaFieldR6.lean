import Feit.SourceUniformBetaValueR6
import Feit.SourceUniformScalarChoiceR6

/-! The a=1 source lower field bound for the same selected beta, with the
required scalar constructed from the actual degree-one source torus. No
scalar existence/order/power premise remains. The original chi selection,
LiesAbove link and explicit normalized lambda remain visible. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUniformBetaFieldR6
open SourceUniformBetaCentralR6 SourceUniformBetaValueR6 SourceUniformScalarChoiceR6
open SourceUniformScalarArithmeticR6 ScalarRootJoinCongruenceR3
open OrdinaryUniformRootCosetR6 ActualSourceScalarLabelsR5 FiniteTorusCharacterFourierR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open CenteredJordanSumR2 CenteredUnitaryFiltrationR2 CenteredUnitaryTransvectionsR3
open CenteredUnitaryUnipotentGenerationR3 CenteredUnitaryScalarCentralizerR3
open DeterminantScalarTorusR5 FullGreenCharacterFormulaInputR4

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0}) (b : ℤ)

section Linear
variable (hGL : LinearCharacterFormulaInput h hb hJordan)
  (hstable : Stable (scalarFrobenius F L) k lam)
  (hnormalized : (ψ lam).val = chosenRoot k (Nat.card F - 1) 1 b)
  (χ : Irr (Matrix.SpecialLinearGroup (Index (UniformStaircaseLengthsR2.lengths k 1)) F))
  (hχ : characterInnerProduct
    (SourceLinearStaircaseIsotypicR3.eta F (UniformStaircaseLengthsR2.lengths k 1) p :
      SourceLinearStaircaseIsotypicR3.upper F (UniformStaircaseLengthsR2.lengths k 1) → ℂ)
    ((χ : _ → ℂ) ∘ (SourceLinearStaircaseIsotypicR3.upper F
      (UniformStaircaseLengthsR2.lengths k 1)).subtype) = 1)
  (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL χ
    (linearXi F L p ψ k hkp lam h hb hJordan hGL hstable))

include hAbove hnormalized in
theorem linear_beta_field :
    cyclotomicField (Nat.gcd k (Nat.card F - 1) /
      Nat.gcd (Nat.gcd k (Nat.card F - 1)) b.natAbs) ≤
      (SourceLinearStaircaseIsotypicR3.beta F (UniformStaircaseLengthsR2.lengths k 1) p χ hχ).field := by
  obtain ⟨c, hc, hpow⟩ := exists_gcd_scalar F L p ψ (scalarFrobenius F L) (Nat.card F : ℤ)
    (linear_power F L) (linear_cast_zero F L) k
  let y := (linearUnitsEquiv F L).symm c
  have hyk : y ^ k = 1 := by
    apply (linearUnitsEquiv F L).injective
    rw [map_pow, map_one, show linearUnitsEquiv F L y = c from (linearUnitsEquiv F L).apply_symm_apply c]
    exact Subtype.ext hpow
  have hyo : orderOf y = Nat.gcd k (Nat.card F - 1) := by
    have he : (linearUnitsEquiv F L y).val = c.val :=
      congrArg Subtype.val ((linearUnitsEquiv F L).apply_symm_apply c)
    have hm : orderOf (linearUnitsEquiv F L y).val = orderOf y := by
      rw [linearUnitsEquiv_val]
      exact orderOf_injective (Units.map (algebraMap F L).toMonoidHom)
        (unitsMap_injective (algebraMap F L)) y
    rw [he] at hm
    exact hm.symm.trans (by simpa only [linear_signed_modulus F, one_mul, Int.natAbs_natCast] using hc)
  exact linear_beta_field_lower F L p ψ k hkp lam h hb hJordan b hGL hstable hnormalized y hyk χ hχ hAbove
    (Nat.gcd k (Nat.card F - 1)) (Nat.gcd_pos_of_pos_left _ (NeZero.pos k)) hyo

end Linear

section Unitary
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K = 2)
  (e : K →ₐ[F] L) (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (hstable : Stable (inverseFrobenius F L) k lam)
  (hnormalized : (ψ lam).val = chosenRoot k (Nat.card F + 1) (-1) b)

local instance : Finite (specialUnitarySubgroup F K hquad (UniformStaircaseLengthsR2.lengths k 1)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (χ : Irr (specialUnitarySubgroup F K hquad (UniformStaircaseLengthsR2.lengths k 1)))
  (hχ : characterInnerProduct
    (SourceUnitaryStaircaseIsotypicR3.eta F K hquad (UniformStaircaseLengthsR2.lengths k 1) p :
      SourceUnitaryStaircaseIsotypicR3.upper F K hquad (UniformStaircaseLengthsR2.lengths k 1) → ℂ)
    ((χ : _ → ℂ) ∘ (SourceUnitaryStaircaseIsotypicR3.upper F K hquad
      (UniformStaircaseLengthsR2.lengths k 1)).subtype) = 1)
  (hAbove : Irr.LiesAbove (specialUnitaryInclusion F K hquad (UniformStaircaseLengthsR2.lengths k 1)) χ
    (unitaryXi F L p ψ k hkp lam h hb hJordan K hquad e hGU hstable))

include hAbove hnormalized in
theorem unitary_beta_field :
    cyclotomicField (Nat.gcd k (Nat.card F + 1) /
      Nat.gcd (Nat.gcd k (Nat.card F + 1)) b.natAbs) ≤
      (SourceUnitaryStaircaseIsotypicR3.beta F K hquad (UniformStaircaseLengthsR2.lengths k 1) p χ hχ).field := by
  obtain ⟨c, hc, hpow⟩ := exists_gcd_scalar F L p ψ (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_power F L) (unitary_cast_zero F L) k
  let y := (unitaryUnitsEquiv F L K hquad e).symm c
  have hyk : y ^ k = 1 := by
    apply (unitaryUnitsEquiv F L K hquad e).injective
    rw [map_pow, map_one, show unitaryUnitsEquiv F L K hquad e y = c from
      (unitaryUnitsEquiv F L K hquad e).apply_symm_apply c]
    exact Subtype.ext hpow
  have hyo : orderOf y = Nat.gcd k (Nat.card F + 1) := by
    have he : (unitaryUnitsEquiv F L K hquad e y).val = c.val :=
      congrArg Subtype.val ((unitaryUnitsEquiv F L K hquad e).apply_symm_apply c)
    have hm : orderOf (unitaryUnitsEquiv F L K hquad e y).val = orderOf y := by
      rw [unitaryUnitsEquiv_val]
      exact (orderOf_injective (Units.map e.toRingHom.toMonoidHom) (unitsMap_injective e.toRingHom) y.val).trans
        (orderOf_injective (normOneUnits F K hquad).subtype Subtype.val_injective y)
    rw [he] at hm
    exact hm.symm.trans (by simpa only [unitary_signed_modulus F, neg_one_mul, Int.natAbs_neg, Int.natAbs_natCast] using hc)
  exact unitary_beta_field_lower F L p ψ k hkp lam h hb hJordan b K hquad e hGU hstable hnormalized y hyk χ hχ hAbove
    (Nat.gcd k (Nat.card F + 1)) (Nat.gcd_pos_of_pos_left _ (NeZero.pos k)) hyo

end Unitary
end Feit.SourceUniformBetaFieldR6
