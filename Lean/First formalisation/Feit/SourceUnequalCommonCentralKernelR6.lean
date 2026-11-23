import Feit.SourceUnequalLinearCentralKernelR6
import Feit.SourceUnequalUnitaryCentralKernelR6
import Feit.NormalizedCentralKernelR6

/-! The original unequal constituent and its actual selected beta have the
same whole-center normalized kernel, with the manuscript gcd cardinality.
The multiplicity-one selector is explicit; no scalar value is a premise. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnequalCommonCentralKernelR6
open SourceSelectorCoverR2 OrdinaryUniformSelectorGeometryR6

namespace Linear
open OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6
open FiniteMatrixPrimaryOrbitsR3 SourceUnequalActualAdamsR6
open FullGreenFormulaCharactersR4 SourceUnequalCentralExponentR6
open SourceUnequalCentralCharactersR6 SourceUniformScalarArithmeticR6
open FiniteCyclicPowerKernelR6 ClassicalCenterEmbeddingR6
open DeterminantScalarTorusR5
open ScalarRootJoinCongruenceR3

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p) (hq : Odd (Nat.card F))
  (lam : Lˣ) (a b : ℕ) (ha : 0<a) (hb : 0<b) (t : ℤ)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hbasis : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hbasis hJordan)
  (hstable : Stable (scalarFrobenius F L) k lam)
  (hnormalized : (ψ lam).val=chosenRoot k (Nat.card F-1) 1 t)

local notation "N" => rank k a b
local notation "ρ" => linearCharacter h hbasis hJordan hGL F L N (rank_pos ha hb)
  (linearLabel F L p ψ k h2kp lam a b ha hb hstable)
local notation "E" => centralExponent (Nat.card F-1) k a b 1 t


include hq hnormalized in
theorem common_kernel_cards (χ : Irr (Matrix.SpecialLinearGroup (Fin N) F))
    (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL χ ρ)
    (U : Subgroup (Matrix.SpecialLinearGroup (Fin N) F)) (η : Irr U)
    (hmult : characterInnerProduct (η : U→ℂ)
      (χ.realization.representation.character ∘ U.subtype)=1) :
    Nat.card {z : Subgroup.center (Matrix.SpecialLinearGroup (Fin N) F) // χ z.val/χ 1=1}=
      Nat.gcd (Nat.gcd N (Nat.card F-1)) (E).natAbs ∧
    Nat.card {z : Subgroup.center (Matrix.SpecialLinearGroup (Fin N) F) //
      beta χ.realization.representation U η hmult (centerInclusion U η z)/
        beta χ.realization.representation U η hmult 1=1}=
      Nat.gcd (Nat.gcd N (Nat.card F-1)) (E).natAbs := by
  have hc := SourceUnequalLinearCentralKernelR6.central_kernel_card
    F L p ψ k h2kp hq lam a b ha hb t h hbasis hJordan hGL hstable hnormalized χ hAbove
  exact ⟨(NormalizedCentralKernelR6.normalized_kernel_card χ).trans hc,
    (NormalizedCentralKernelR6.beta_kernel_card χ U η hmult).trans hc⟩

end Linear

namespace Unitary
open OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6
open FiniteUnitaryEigenKernelProfilesR3 SourceUnequalActualAdamsR6
open FullGreenFormulaCharactersR4 SourceUnequalCentralExponentR6
open SourceUnequalCentralCharactersR6 SourceUniformScalarArithmeticR6
open FiniteCyclicPowerKernelR6 ClassicalCenterEmbeddingR6 StandardUnitaryCenterEquivalenceR6
open DeterminantScalarTorusR5 CenteredStandardSpecialUnitaryR3
open CenteredStandardUnitaryGroupR3 QuadraticFiniteFieldTraceOneR2
open ScalarRootJoinCongruenceR3

open SourceUnequalUnitaryCentralKernelR6
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p) (hq : Odd (Nat.card F))
  (lam : Lˣ) (a b : ℕ) (ha : 0<a) (hb : 0<b) (hab : b<a) (t : ℤ)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hbasis : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hbasis hJordan)
  (hstable : Stable (inverseFrobenius F L) k lam)
  (hnormalized : (ψ lam).val=chosenRoot k (Nat.card F+1) (-1) t)

local instance : Finite (standardSU F K hquad (rank k a b)) := by
  let : Finite K := finite_extension F K hquad
  infer_instance
local instance : Finite (standardGU F K hquad (rank k a b)) := by
  let : Finite K := finite_extension F K hquad
  infer_instance
local notation "N" => rank k a b
local notation "hn" => Nat.le_trans (Nat.le_succ 3)
  (SourceStaircaseRankBoundsR6.unequal_rank_ge_four (NeZero.pos k) hb hab)
local notation "h2" => two_ne_zero_of_odd_card F K hq
local notation "ρ" => unitaryCharacter h hbasis hJordan hGU F K L hquad e N (rank_pos ha hb)
  (unitaryLabel F L p ψ k h2kp lam a b ha hb hstable)
local notation "E" => centralExponent (Nat.card F+1) k a b (-1) t


include hq hab hnormalized in
theorem common_kernel_cards (χ : Irr (standardSU F K hquad N))
    (hAbove : Irr.LiesAbove (toGU F K hquad N) χ ρ)
    (U : Subgroup (standardSU F K hquad N)) (η : Irr U)
    (hmult : characterInnerProduct (η : U→ℂ)
      (χ.realization.representation.character ∘ U.subtype)=1) :
    Nat.card {z : Subgroup.center (standardSU F K hquad N) // χ z.val/χ 1=1}=
      Nat.gcd (Nat.gcd N (Nat.card F+1)) (E).natAbs ∧
    Nat.card {z : Subgroup.center (standardSU F K hquad N) //
      beta χ.realization.representation U η hmult (centerInclusion U η z)/
        beta χ.realization.representation U η hmult 1=1}=
      Nat.gcd (Nat.gcd N (Nat.card F+1)) (E).natAbs := by
  have hc := SourceUnequalUnitaryCentralKernelR6.central_kernel_card
    F L p ψ k h2kp hq lam a b ha hb hab t h hbasis hJordan K hquad e hGU hstable hnormalized χ hAbove
  exact ⟨(NormalizedCentralKernelR6.normalized_kernel_card χ).trans hc,
    (NormalizedCentralKernelR6.beta_kernel_card χ U η hmult).trans hc⟩

end Unitary

end Feit.SourceUnequalCommonCentralKernelR6
