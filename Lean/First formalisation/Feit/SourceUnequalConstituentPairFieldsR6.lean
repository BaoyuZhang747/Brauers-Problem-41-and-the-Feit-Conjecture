import Feit.SourceUnequalAllConstituentFieldsR6
import Feit.OrdinaryUnequalConstituentPairsR6

/-! Every original unequal-staircase restriction constituent admits an actual
proper centered-pair stabilizer and selected beta whose values lie in the
source field K=Q(zeta_r,zeta_p). The same endpoint records the constituent
compositum equality, eta's exact field and agreement of normalized central
restrictions. The literal total eta/rho multiplicity-one assertion remains
OPEN. No selected constituent, pair or beta is supplied, and no missing
cyclotomic beta value, automorphism supplement or matched pair is claimed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceUnequalConstituentPairFieldsR6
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
theorem linear_exists_pair_fields :
    theta.field ⊔ cyclotomicField p = cyclotomicField (Nat.gcd k (Nat.card F - 1) /
      Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs) ⊔ cyclotomicField p ∧
    ∃ (g : StandardLinearInductionR3.generalLinear F (rank k a b))
      (hselect : characterInnerProduct (linearPairEta F k a b hab p g : linearPairUpper F k a b hab g → ℂ)
        (theta.realization.representation.character ∘ (linearPairUpper F k a b hab g).subtype) = 1),
      (linearPairEta F k a b hab p g).field = cyclotomicField p ∧
      Subgroup.center (Matrix.SpecialLinearGroup (Fin (rank k a b)) F) ≤ linearPairLower F k a b hab p g ∧
      linearPairLower F k a b hab p g < ⊤ ∧
      cyclotomicField p ≤ (linearPairBeta F k a b hab p g theta hselect).field ∧
      (linearPairBeta F k a b hab p g theta hselect).field ≤ cyclotomicField (Nat.gcd k (Nat.card F - 1) /
      Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs) ⊔ cyclotomicField p ∧
      ∀ z : Subgroup.center (Matrix.SpecialLinearGroup (Fin (rank k a b)) F),
        linearPairBeta F k a b hab p g theta hselect (centerInclusion _ _ z) /
          linearPairBeta F k a b hab p g theta hselect 1 = theta z.val / theta 1 := by
  have hjoin := SourceUnequalAllConstituentFieldsR6.linear_constituent_field_join
    h hbasis hJordan hGL hsep F L p ψ k h2kp lam a b ha hb hab hstable
    hSL t hlam htotal theta hAbove
  obtain ⟨g, hselect, heta, hZ, hM, hlo, hup, hcenter⟩ :=
    OrdinaryUnequalConstituentPairsR6.linear_exists_pair_for_constituent
      h hbasis hJordan hGL F L p ψ k h2kp lam a b ha hb hab hstable
      theta hAbove htotal
  exact ⟨hjoin, g, hselect, heta, hZ, hM, hlo, hup.trans (le_of_eq hjoin), hcenter⟩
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
theorem unitary_exists_pair_fields :
    theta.field ⊔ cyclotomicField p = cyclotomicField (Nat.gcd k (Nat.card F + 1) /
      Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ⊔ cyclotomicField p ∧
    ∃ (g : standardGU F K hquad (rank k a b))
      (hselect : characterInnerProduct
        (unitaryPairEta F K hquad k a b hab p g : unitaryPairUpper F K hquad k a b hab g → ℂ)
        (theta.realization.representation.character ∘ (unitaryPairUpper F K hquad k a b hab g).subtype) = 1),
      (unitaryPairEta F K hquad k a b hab p g).field = cyclotomicField p ∧
      Subgroup.center (standardSU F K hquad (rank k a b)) ≤ unitaryPairLower F K hquad k a b hab p g ∧
      unitaryPairLower F K hquad k a b hab p g < ⊤ ∧
      cyclotomicField p ≤ (unitaryPairBeta F K hquad k a b hab p g theta hselect).field ∧
      (unitaryPairBeta F K hquad k a b hab p g theta hselect).field ≤ cyclotomicField (Nat.gcd k (Nat.card F + 1) /
      Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ⊔ cyclotomicField p ∧
      ∀ z : Subgroup.center (standardSU F K hquad (rank k a b)),
        unitaryPairBeta F K hquad k a b hab p g theta hselect (centerInclusion _ _ z) /
          unitaryPairBeta F K hquad k a b hab p g theta hselect 1 = theta z.val / theta 1 := by
  have hjoin := SourceUnequalAllConstituentFieldsR6.unitary_constituent_field_join
    h hbasis hJordan hGU hsep F K L hquad e p ψ k h2kp lam a b ha hb hab hstable
    hSU t hlam htotal theta hAbove
  obtain ⟨g, hselect, heta, hZ, hM, hlo, hup, hcenter⟩ :=
    OrdinaryUnequalConstituentPairsR6.unitary_exists_pair_for_constituent
      h hbasis hJordan hGU F K L hquad e p ψ k h2kp lam a b ha hb hab hstable
      theta hAbove htotal
  exact ⟨hjoin, g, hselect, heta, hZ, hM, hlo, hup.trans (le_of_eq hjoin), hcenter⟩
end Unitary

end Feit.SourceUnequalConstituentPairFieldsR6
