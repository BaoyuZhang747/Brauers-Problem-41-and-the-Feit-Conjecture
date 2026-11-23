import Feit.CenteredThetaCoefficientFunctionalR6
import Feit.ThetaSchurEnnolaSignR6
import Feit.FiniteSchurTransposeR6

/-! The actual theta coordinate functional equals a literal HL coordinate
after the constructed finite Schur transpose. Agreement is proved on the
actual Schur spanning family, using the actual group averages. The GU sign
is proved to be constant in the test label. No functional identity, Schur
basis, transpose map or target multiplicity is supplied as new input. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.CenteredThetaFunctionalComparisonR6
open PartitionJordanStringsR3 PartitionShapeEquivalenceR3
open FiniteHomogeneousSymmetricR3 CenteredThetaCoefficientFunctionalR6
open CenteredFactorPartitionR6

section Target
variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (q : ℤ) (n d : ℕ) (hdn : d ≤ n) (mu : PartitionOf d)

def integralEvaluation : HallLittlewoodFractionR3.Coeff →+* ℂ :=
  (Int.castRingHom ℂ).comp (Polynomial.eval₂RingHom (Int.castRingHom ℤ) q)

def transposeCoefficient : space ℂ n d →ₗ[ℂ] ℂ :=
  (Finsupp.lapply ((allEquiv n d hdn).symm mu)).comp
    ((SpecializedHallLittlewoodBasisR3.basis h hb (integralEvaluation q) n d).repr.toLinearMap.comp
      (FiniteSchurTransposeR6.schurTranspose h hb ht ℂ n d hdn))

theorem transposeCoefficient_partition
    (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h) (lam : PartitionOf d) :
    transposeCoefficient h hb ht q n d hdn mu
      (FiniteSchurHomogeneityR3.schurVector ℂ n d ((allEquiv n d hdn).symm lam)) =
      ((HallLittlewoodSchurTriangularityR3.evaluatedCoefficient h hb q
        ((partitionEquiv d).symm (partitionTranspose lam)) ((partitionEquiv d).symm mu) : ℤ) : ℂ) := by
  simp only [transposeCoefficient, LinearMap.comp_apply, Finsupp.lapply_apply,
    LinearEquiv.coe_coe, FiniteSchurTransposeR6.schurTranspose_partition]
  change SpecializedHallLittlewoodBasisR3.coefficients h hb (integralEvaluation q)
    (FiniteSchurHomogeneityR3.schurVector ℂ n d ((allEquiv n d hdn).symm (partitionTranspose lam)))
    ((allEquiv n d hdn).symm mu) = _
  rw [HallLittlewoodSchurStabilityR6.specialized_schur_coordinates h hb hs
    (integralEvaluation q) d n d hdn le_rfl (partitionTranspose lam) mu,
    SpecializedHallLittlewoodBasisR3.schur_coefficients]
  rfl

end Target

section Linear
open CenteredUnipotentHeisenbergR2
variable (F : Type) [Field F] [Finite F]
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (L : Type) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hn : 0 < ∑ s, lengths s) (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (n : ℕ) (hdn : (∑ s, lengths s) ≤ n)
  (hp : ∀ s, 0 < lengths s)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hGL : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
  (hm : AllPartitionKostkaMultiplicityInputR3.LinearMultiplicityInput h hb hJordan)

include hs hdual hGL hm in
theorem linearThetaFunctional_eq :
    linearThetaFunctional F lengths L hJordan hn p h hb n hdn =
      ((eta F lengths p).degree : ℂ) •
        transposeCoefficient h hb ht (Nat.card F) n (∑ s, lengths s) hdn (partition lengths hp) := by
  apply FiniteSchurSpanningR6.linearMap_ext n (∑ s, lengths s) h hb ht
    (integralEvaluation (Nat.card F))
  intro mu
  let lam : PartitionOf (∑ s, lengths s) := allEquiv n (∑ s, lengths s) hdn mu
  have he : mu = (allEquiv n (∑ s, lengths s) hdn).symm lam :=
    ((allEquiv n (∑ s, lengths s) hdn).symm_apply_apply mu).symm
  rw [he, LinearMap.smul_apply, smul_eq_mul,
    transposeCoefficient_partition h hb ht (Nat.card F) n (∑ s, lengths s) hdn
      (partition lengths hp) hs lam]
  exact linearThetaFunctional_schur F lengths L hJordan hn p h hb n hdn hp hs hdual hGL hm lam

end Linear

section Unitary
open CenteredUnitaryThetaRadicalR3 CenteredUnitaryHeisenbergR3
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (L : Type) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hn : 0 < ∑ s, lengths s) (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (n : ℕ) (hdn : (∑ s, lengths s) ≤ n)
  (hp : ∀ s, 0 < lengths s)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hGU : GreenCharacterFormulaInputR3.UnitaryCharacterFormulaInput h hb hJordan)
  (hm : AllPartitionKostkaMultiplicityInputR3.UnitaryMultiplicityInput h hb hJordan)

include hs hdual hGU hm in
theorem unitaryThetaFunctional_eq :
    unitaryThetaFunctional F K hquad lengths L e hJordan hn p h hb n hdn =
      (((eta F K hquad lengths p).degree : ℂ) *
        (-1 : ℂ)^((∑ s, lengths s)/2 + StaircaseSchurCoefficientR3.statistic (partition lengths hp))) •
        transposeCoefficient h hb ht (-(Nat.card F : ℤ)) n (∑ s, lengths s) hdn
          (partition lengths hp) := by
  apply FiniteSchurSpanningR6.linearMap_ext n (∑ s, lengths s) h hb ht
    (integralEvaluation (-(Nat.card F : ℤ)))
  intro mu
  let lam : PartitionOf (∑ s, lengths s) := allEquiv n (∑ s, lengths s) hdn mu
  have he : mu = (allEquiv n (∑ s, lengths s) hdn).symm lam :=
    ((allEquiv n (∑ s, lengths s) hdn).symm_apply_apply mu).symm
  rw [he, LinearMap.smul_apply, smul_eq_mul,
    transposeCoefficient_partition h hb ht (-(Nat.card F : ℤ)) n (∑ s, lengths s) hdn
      (partition lengths hp) hs lam]
  have hv := unitaryThetaFunctional_schur_signed F K hquad lengths L e hJordan hn p h hb n hdn
    hp hs hdual hGU hm lam
  simp only [Rat.cast_pow, Rat.cast_neg, Rat.cast_one] at hv
  have hmultiply := congrArg
    (fun z : ℂ => (-1 : ℂ)^((∑ s, lengths s)/2 +
      FiniteGreenAlphabetR3.partitionStatistic lam.val.transpose) * z) hv
  rw [← mul_assoc, ThetaSchurEnnolaSignR6.neg_one_power_square, one_mul] at hmultiply
  rw [hmultiply]
  have hsign := congrArg (fun z : ℤ => (z : ℂ))
    (ThetaSchurEnnolaSignR6.greenSign_signedTranspose h hb (Nat.card F : ℤ)
      lam (partition lengths hp))
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at hsign
  rw [mul_left_comm, hsign]
  ring

end Unitary
end Feit.CenteredThetaFunctionalComparisonR6
