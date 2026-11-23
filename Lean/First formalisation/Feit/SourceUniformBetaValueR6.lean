import Feit.SourceUniformBetaNormalizedR6
import Feit.SourceUniformScalarArithmeticR6

/-! Concrete split/unitary a=1 selected beta values, with q-1 and q+1 and
their parity conditions derived from the actual finite field. The resulting
primitive power gives a lower bound for the field of this same beta. This
does not prove a family-wide selection theorem or the opposite field bound. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUniformBetaValueR6
open SourceUniformBetaCentralR6 SourceUniformBetaNormalizedR6 SourceUniformScalarValueR6
open SourceUniformScalarArithmeticR6 SourceUniformEigenvalueProductR6 ScalarRootJoinCongruenceR3
open OrdinaryUniformRootCosetR6 ActualSourceScalarLabelsR5 FiniteTorusCharacterFourierR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open CenteredJordanSumR2 CenteredUnitaryFiltrationR2 CenteredUnitaryTransvectionsR3
open CenteredUnitaryUnipotentGenerationR3 CenteredUnitaryScalarCentralizerR3
open DeterminantScalarTorusR5 FullGreenCharacterFormulaInputR4 PrimitivePowerValueFieldR3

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
  (x : Fˣ) (hx : x ^ k = 1)
  (χ : Irr (Matrix.SpecialLinearGroup (Index (UniformStaircaseLengthsR2.lengths k 1)) F))
  (hχ : characterInnerProduct
    (SourceLinearStaircaseIsotypicR3.eta F (UniformStaircaseLengthsR2.lengths k 1) p :
      SourceLinearStaircaseIsotypicR3.upper F (UniformStaircaseLengthsR2.lengths k 1) → ℂ)
    ((χ : _ → ℂ) ∘ (SourceLinearStaircaseIsotypicR3.upper F
      (UniformStaircaseLengthsR2.lengths k 1)).subtype) = 1)
  (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL χ
    (linearXi F L p ψ k hkp lam h hb hJordan hGL hstable))

include hAbove hnormalized in
theorem linear_beta_value :
    SourceLinearStaircaseIsotypicR3.beta F (UniformStaircaseLengthsR2.lengths k 1) p χ hχ
      (CenteredLinearScalarElementR5.lowerElement F (UniformStaircaseLengthsR2.lengths k 1) 0 p x
        (by simpa [UniformStaircaseLengthsR2.lengths] using hx)) =
      SourceLinearStaircaseIsotypicR3.beta F (UniformStaircaseLengthsR2.lengths k 1) p χ hχ 1 *
        (((ψ (linearUnitsEquiv F L x).val).val : ℂ) ^ sourceExponent (Nat.card F - 1) k 1 b) := by
  let : NeZero (Nat.card F - 1) := ⟨(linear_modulus_pos F).ne'⟩
  exact linear_beta_normalized F L p ψ k hkp lam h hb hJordan (Nat.card F - 1) b
    (modulus_parities F L p k hkp).1 hGL hstable
    (by simpa only [one_mul] using linear_signed_modulus F) hnormalized x hx χ hχ hAbove

include hAbove hnormalized hx in
theorem linear_beta_field_lower (t : ℕ) (ht : 0 < t) (horder : orderOf x = t) :
    cyclotomicField (t / Nat.gcd t b.natAbs) ≤
      (SourceLinearStaircaseIsotypicR3.beta F (UniformStaircaseLengthsR2.lengths k 1) p χ hχ).field := by
  let : NeZero (Nat.card F - 1) := ⟨(linear_modulus_pos F).ne'⟩
  let β := SourceLinearStaircaseIsotypicR3.beta F (UniformStaircaseLengthsR2.lengths k 1) p χ hχ
  let z := CenteredLinearScalarElementR5.lowerElement F (UniformStaircaseLengthsR2.lengths k 1) 0 p x
    (by simpa [UniformStaircaseLengthsR2.lengths] using hx)
  have hc : orderOf (linearUnitsEquiv F L x).val = t := by
    rw [linearUnitsEquiv_val]
    exact (orderOf_injective (Units.map (algebraMap F L).toMonoidHom)
      (unitsMap_injective (algebraMap F L)) x).trans horder
  obtain ⟨s, hs, he, hp⟩ := normalized_pairing_rat_primitive F L p ψ k hkp
    (scalarFrobenius F L) lam hstable (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L)
    (Nat.card F - 1) 1 b (Or.inl rfl) (linear_signed_modulus F)
    (modulus_parities F L p k hkp).1 hnormalized t ht (linearUnitsEquiv F L x) hc
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hr : (β.degree : ℚ) * s ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr β.degree_pos.ne') hs0
  have hv : β z = (((β.degree : ℚ) * s : ℚ) : ℂ) *
      (((ψ (linearUnitsEquiv F L x).val).val : ℂ) ^ b) := by
    rw [linear_beta_uniform F L p ψ k hkp lam h hb hJordan hGL hstable x hx χ hχ hAbove,
      Irr.apply_one]
    simp only [linearPairing]
    rw [he]
    simp only [Rat.cast_mul, Rat.cast_natCast, mul_assoc, β]
  have hf := cyclotomic_le_characterField_of_value (β : _ → ℂ) z
    (quotient_gcd_pos ht b.natAbs) hp (1 : ℤ) hr (by simpa only [zpow_one] using hv)
  simpa only [Int.natAbs_one, Nat.gcd_one_right, Nat.div_one, Irr.field, β] using hf

end Linear

section Unitary
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K = 2)
  (e : K →ₐ[F] L) (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (hstable : Stable (inverseFrobenius F L) k lam)
  (hnormalized : (ψ lam).val = chosenRoot k (Nat.card F + 1) (-1) b)
  (x : normOneUnits F K hquad) (hx : x ^ k = 1)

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
theorem unitary_beta_value :
    SourceUnitaryStaircaseIsotypicR3.beta F K hquad (UniformStaircaseLengthsR2.lengths k 1) p χ hχ
      (CenteredUnitaryScalarElementR5.lowerElement F K hquad (UniformStaircaseLengthsR2.lengths k 1)
        0 (one_positive k) x (by simpa [UniformStaircaseLengthsR2.lengths] using hx) p) =
      SourceUnitaryStaircaseIsotypicR3.beta F K hquad (UniformStaircaseLengthsR2.lengths k 1) p χ hχ 1 *
        (((ψ (unitaryUnitsEquiv F L K hquad e x).val).val : ℂ) ^
          (-sourceExponent (Nat.card F + 1) k (-1) b)) := by
  let : NeZero (Nat.card F + 1) := ⟨(unitary_modulus_pos F).ne'⟩
  exact unitary_beta_normalized F L p ψ k hkp lam h hb hJordan (Nat.card F + 1) b
    (modulus_parities F L p k hkp).2 K hquad e hGU hstable
    (by simpa only [neg_one_mul] using unitary_signed_modulus F) hnormalized x hx χ hχ hAbove

include hAbove hnormalized hx in
theorem unitary_beta_field_lower (t : ℕ) (ht : 0 < t) (horder : orderOf x = t) :
    cyclotomicField (t / Nat.gcd t b.natAbs) ≤
      (SourceUnitaryStaircaseIsotypicR3.beta F K hquad (UniformStaircaseLengthsR2.lengths k 1) p χ hχ).field := by
  let : NeZero (Nat.card F + 1) := ⟨(unitary_modulus_pos F).ne'⟩
  let β := SourceUnitaryStaircaseIsotypicR3.beta F K hquad (UniformStaircaseLengthsR2.lengths k 1) p χ hχ
  let z := CenteredUnitaryScalarElementR5.lowerElement F K hquad (UniformStaircaseLengthsR2.lengths k 1)
    0 (one_positive k) x (by simpa [UniformStaircaseLengthsR2.lengths] using hx) p
  have hc : orderOf (unitaryUnitsEquiv F L K hquad e x).val = t := by
    rw [unitaryUnitsEquiv_val]
    exact (orderOf_injective (Units.map e.toRingHom.toMonoidHom) (unitsMap_injective e.toRingHom) x.val).trans
      ((orderOf_injective (normOneUnits F K hquad).subtype Subtype.val_injective x).trans horder)
  obtain ⟨s, hs, he, hp⟩ := normalized_pairing_rat_primitive F L p ψ k hkp
    (inverseFrobenius F L) lam hstable (-(Nat.card F : ℤ)) (unitary_power F L) (unitary_cast_zero F L)
    (Nat.card F + 1) (-1) b (Or.inr rfl) (unitary_signed_modulus F)
    (modulus_parities F L p k hkp).2 hnormalized t ht (unitaryUnitsEquiv F L K hquad e x) hc
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hr : (β.degree : ℚ) * s ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr β.degree_pos.ne') hs0
  have hv : β z = (((β.degree : ℚ) * s : ℚ) : ℂ) *
      (((ψ (unitaryUnitsEquiv F L K hquad e x).val).val : ℂ) ^ b) := by
    rw [unitary_beta_uniform F L p ψ k hkp lam h hb hJordan K hquad e hGU hstable x hx χ hχ hAbove,
      Irr.apply_one]
    simp only [unitaryPairing]
    rw [he]
    simp only [Rat.cast_mul, Rat.cast_natCast, mul_assoc, β]
  have hf := cyclotomic_le_characterField_of_value (β : _ → ℂ) z
    (quotient_gcd_pos ht b.natAbs) hp (1 : ℤ) hr (by simpa only [zpow_one] using hv)
  simpa only [Int.natAbs_one, Nat.gcd_one_right, Nat.div_one, Irr.field, β] using hf

end Unitary
end Feit.SourceUniformBetaValueR6
