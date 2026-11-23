import Feit.SourceUnequalConstituentPairFieldsR6
import Feit.SourceUniformSmallFieldsR6

/-! The actual unequal-staircase field clause in the source case r<=2.
Every original constituent admits a constructed proper centered pair and
actual beta satisfying Q(beta)=Q(chi,zeta_p)=Q(zeta_r,zeta_p), together with
the same normalized central character. Only the elementary cyclotomic_small
lemma is reused from the uniform small-field module, not any uniform label,
pair or character. Original lambda/psi/e, both colours, and k=1 are retained.
The original total eta/rho multiplicity-one assertion remains OPEN; the full
automorphism supplement and matched-pair conclusion are not asserted. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceUnequalSmallFieldsR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open SourcePacketCriterionR6 SourcePacketTwoColourR6
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open NilpotentJordanBasisInputR3 FiniteSourceTwoColourTorusR6 OrdinaryUniformRootCosetR6
open SourceScalarCyclotomicExponentR6 OrdinarySelectedCyclotomicR6
open OrdinaryUnequalSelectorCoordinatesR6 SourcePacketCyclotomicEquationR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hbasis : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

open StandardUnitaryDeterminantQuotientR3

open OrdinaryUnequalConstituentPairsR6 SelectorStabilizerGeometryR2
open OrdinaryUniformSelectorGeometryR6

section Linear
variable (hGL : LinearCharacterFormulaInput h hbasis hJordan)
  (hsep : LinearFormulaInjectivityInput h hbasis hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : b < a)
  (hstable : Stable (scalarFrobenius F L) k lam)

variable (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin (rank k a b)) F))
  (t : ℤ) (hlam : (ψ lam).val ^ ((Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (htotal : characterInnerProduct (linearEta F k a b hab p : linearUpper F k a b hab → ℂ)
    ((linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
      (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ∘ (Matrix.SpecialLinearGroup.toGL) ∘ (linearUpper F k a b hab).subtype) = 1)


variable (theta : Irr (Matrix.SpecialLinearGroup (Fin (rank k a b)) F))
  (hAbove : Irr.LiesAbove (Matrix.SpecialLinearGroup.toGL) theta (linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
      (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)))

include hsep hlam htotal hSL hAbove in
theorem linear_exists_pair_exact_fields (hrsmall : (Nat.gcd k (Nat.card F - 1) /
      Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs) ≤ 2) :
    theta.field ⊔ cyclotomicField p = cyclotomicField (Nat.gcd k (Nat.card F - 1) /
      Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs) ⊔ cyclotomicField p ∧
    ∃ (g : StandardLinearInductionR3.generalLinear F (rank k a b))
      (hselect : characterInnerProduct (linearPairEta F k a b hab p g : linearPairUpper F k a b hab g → ℂ)
        (theta.realization.representation.character ∘ (linearPairUpper F k a b hab g).subtype) = 1),
      (linearPairEta F k a b hab p g).field = cyclotomicField p ∧
      Subgroup.center (Matrix.SpecialLinearGroup (Fin (rank k a b)) F) ≤ linearPairLower F k a b hab p g ∧
      linearPairLower F k a b hab p g < ⊤ ∧
      (linearPairBeta F k a b hab p g theta hselect).field = cyclotomicField (Nat.gcd k (Nat.card F - 1) /
      Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs) ⊔ cyclotomicField p ∧
      ∀ z : Subgroup.center (Matrix.SpecialLinearGroup (Fin (rank k a b)) F),
        linearPairBeta F k a b hab p g theta hselect (centerInclusion _ _ z) /
          linearPairBeta F k a b hab p g theta hselect 1 = theta z.val / theta 1 := by
  obtain ⟨hjoin, g, hselect, heta, hZ, hM, hlo, hup, hcenter⟩ :=
    SourceUnequalConstituentPairFieldsR6.linear_exists_pair_fields
      h hbasis hJordan hGL hsep F L p ψ k h2kp lam a b ha hb hab hstable
      hSL t hlam htotal theta hAbove
  have hr : 0 < (Nat.gcd k (Nat.card F - 1) /
      Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs) :=
    PrimitivePowerValueFieldR3.quotient_gcd_pos
      (Nat.gcd_pos_of_pos_left (Nat.card F - 1) (NeZero.pos k)) t.natAbs
  have hcollapse := SourceUniformSmallFieldsR6.cyclotomic_small _ hr hrsmall
  refine ⟨hjoin, g, hselect, heta, hZ, hM, le_antisymm hup ?_, hcenter⟩
  simpa only [hcollapse, bot_sup_eq] using hlo
end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hbasis hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hbasis hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : b < a)
  (hstable : Stable (inverseFrobenius F L) k lam)

local instance : Finite (standardGU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (hSU : BrauerRealisationInput (standardSU F K hquad (rank k a b)))
  (t : ℤ) (hlam : (ψ lam).val ^ (-(Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (htotal : characterInnerProduct (unitaryEta F K hquad k a b hab p : unitaryUpper F K hquad k a b hab → ℂ)
    ((unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ∘ (toGU F K hquad (rank k a b)) ∘ (unitaryUpper F K hquad k a b hab).subtype) = 1)


variable (theta : Irr (standardSU F K hquad (rank k a b)))
  (hAbove : Irr.LiesAbove (toGU F K hquad (rank k a b)) theta (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)))

include hsep hlam htotal hSU hAbove in
theorem unitary_exists_pair_exact_fields (hrsmall : (Nat.gcd k (Nat.card F + 1) /
      Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ≤ 2) :
    theta.field ⊔ cyclotomicField p = cyclotomicField (Nat.gcd k (Nat.card F + 1) /
      Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ⊔ cyclotomicField p ∧
    ∃ (g : standardGU F K hquad (rank k a b))
      (hselect : characterInnerProduct
        (unitaryPairEta F K hquad k a b hab p g : unitaryPairUpper F K hquad k a b hab g → ℂ)
        (theta.realization.representation.character ∘ (unitaryPairUpper F K hquad k a b hab g).subtype) = 1),
      (unitaryPairEta F K hquad k a b hab p g).field = cyclotomicField p ∧
      Subgroup.center (standardSU F K hquad (rank k a b)) ≤ unitaryPairLower F K hquad k a b hab p g ∧
      unitaryPairLower F K hquad k a b hab p g < ⊤ ∧
      (unitaryPairBeta F K hquad k a b hab p g theta hselect).field = cyclotomicField (Nat.gcd k (Nat.card F + 1) /
      Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ⊔ cyclotomicField p ∧
      ∀ z : Subgroup.center (standardSU F K hquad (rank k a b)),
        unitaryPairBeta F K hquad k a b hab p g theta hselect (centerInclusion _ _ z) /
          unitaryPairBeta F K hquad k a b hab p g theta hselect 1 = theta z.val / theta 1 := by
  obtain ⟨hjoin, g, hselect, heta, hZ, hM, hlo, hup, hcenter⟩ :=
    SourceUnequalConstituentPairFieldsR6.unitary_exists_pair_fields
      h hbasis hJordan hGU hsep F K L hquad e p ψ k h2kp lam a b ha hb hab hstable
      hSU t hlam htotal theta hAbove
  have hr : 0 < (Nat.gcd k (Nat.card F + 1) /
      Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) :=
    PrimitivePowerValueFieldR3.quotient_gcd_pos
      (Nat.gcd_pos_of_pos_left (Nat.card F + 1) (NeZero.pos k)) t.natAbs
  have hcollapse := SourceUniformSmallFieldsR6.cyclotomic_small _ hr hrsmall
  refine ⟨hjoin, g, hselect, heta, hZ, hM, le_antisymm hup ?_, hcenter⟩
  simpa only [hcollapse, bot_sup_eq] using hlo
end Unitary

end Feit.SourceUnequalSmallFieldsR6
