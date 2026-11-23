import Feit.SourceUniformBetaFieldR6
import Feit.OrdinaryUniformAmbientCoordinatesR6
import Feit.SourceUniformNormalizationR6
import Feit.SourceUniformSelectedFieldsR6

/-! The actual a=1 canonical selected beta has its source cyclotomic field.
The primitive-value lower bound is transported from the original centered
beta through proved matrix/selector equivalences. A normalized parameter is
constructed internally with the same actual restriction packet, leaving the
original lambda and whole psi in the public statements. Neither a value nor
a field comparison is supplied as a premise. Equality additionally retains
the literal total eta restriction multiplicity one as an OPEN manuscript
obligation. No selection existence or full Proposition 6.2 is concluded. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUniformCanonicalBetaFieldsR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open SourcePacketCriterionR6 OrdinaryUniformActualLabelsR6
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open NilpotentJordanBasisInputR3 OrdinaryUniformTorusLabelR6 OrdinaryUniformRootCosetR6
open OrdinaryUniformSelectorCoordinatesR6 OrdinaryUniformBetaCoordinatesR6
open OrdinaryUniformAmbientCoordinatesR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : LinearCharacterFormulaInput h hb hJordan)
  (hsep : LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (hstable : Stable (scalarFrobenius F L) k lam)
  (b : ℤ)
  (hlam : (ψ lam).val ^ ((Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ b)
  (chi : Irr (Matrix.SpecialLinearGroup (Fin (rank k 1)) F))
  (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
    (linearRho h hb hJordan hGL F L (rank k 1) (rank_pos Nat.one_pos) p ψ
      (linearScalarLabel F L p ψ k hkp lam 1 Nat.one_pos hstable)))
  (hmult : characterInnerProduct (linearEta F k 1 p : linearUpper F k 1 → ℂ)
    ((chi : _ → ℂ) ∘ (linearUpper F k 1).subtype) = 1)

include hsep hlam hAbove in
theorem linear_beta_field_lower :
    cyclotomicField (Nat.gcd k (Nat.card F - 1) /
      Nat.gcd (Nat.gcd k (Nat.card F - 1)) b.natAbs) ≤
      (linearBeta F k 1 p chi hmult).field := by
  obtain ⟨lam0, hs, hnormalized, hpacket⟩ :=
    SourceUniformNormalizationR6.linear_exists_normalized_packet
      h hb hJordan hGL hsep F L p ψ k hkp lam 1 Nat.one_pos hstable b hlam
  have ha0 : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
      (linearRho h hb hJordan hGL F L (rank k 1) (rank_pos Nat.one_pos) p ψ
        (linearScalarLabel F L p ψ k hkp lam0 1 Nat.one_pos hs)) := by
    change chi ∈ linearPacket h hb hJordan hGL F L (rank k 1) (rank_pos Nat.one_pos) p ψ
      (linearScalarLabel F L p ψ k hkp lam0 1 Nat.one_pos hs)
    rw [← hpacket]
    exact hAbove
  have horiginal : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL
      (VirtualFiberProduct.pullbackIrr (linearEquiv F k 1) chi)
      (SourceUniformBetaCentralR6.linearXi F L p ψ k hkp lam0 h hb hJordan hGL hs) := by
    exact (linear_liesAbove_iff F k 1 chi
      (linearRho h hb hJordan hGL F L (rank k 1) (rank_pos Nat.one_pos) p ψ
        (linearScalarLabel F L p ψ k hkp lam0 1 Nat.one_pos hs))).mpr ha0
  have hlow := SourceUniformBetaFieldR6.linear_beta_field F L p ψ k hkp lam0
    h hb hJordan b hGL hs hnormalized
    (VirtualFiberProduct.pullbackIrr (linearEquiv F k 1) chi)
    (linear_multiplicity F k 1 p chi hmult) horiginal
  exact hlow.trans (le_of_eq
    (OrdinaryUniformBetaCoordinatesR6.linear_beta_field F k 1 p chi hmult))

variable (hk : 2 ≤ k)
  (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin (rank k 1)) F))
  (htotal : characterInnerProduct (linearEta F k 1 p : linearUpper F k 1 → ℂ)
    ((linearRho h hb hJordan hGL F L (rank k 1) (rank_pos Nat.one_pos) p ψ
      (linearScalarLabel F L p ψ k hkp lam 1 Nat.one_pos hstable)) ∘
      Matrix.SpecialLinearGroup.toGL ∘ (linearUpper F k 1).subtype) = 1)

include hsep hlam hAbove hk hSL htotal in
theorem linear_beta_field_eq :
    (linearBeta F k 1 p chi hmult).field =
      cyclotomicField (Nat.gcd k (Nat.card F - 1) /
        Nat.gcd (Nat.gcd k (Nat.card F - 1)) b.natAbs) ⊔ cyclotomicField p := by
  apply le_antisymm
  · exact SourceUniformSelectedFieldsR6.linear_beta_field_le
      h hb hJordan hGL hsep F L p ψ k hkp hk lam 1 Nat.one_pos hstable
      hSL b hlam chi hAbove (linear_realization_multiplicity F k 1 p chi hmult) htotal
  · exact sup_le (linear_beta_field_lower
      h hb hJordan hGL hsep F L p ψ k hkp lam hstable b hlam chi hAbove hmult)
      (linear_beta_field_bounds F k 1 p chi hmult hk (by decide)).1
end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (hstable : Stable (inverseFrobenius F L) k lam)
  (b : ℤ)
  (hlam : (ψ lam).val ^ (-(Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ b)

local instance : Finite (standardGU F K hquad (rank k 1)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (rank k 1)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (SourceUnitaryStaircaseIsotypicR3.Ambient F K hquad
    (CenteredUnipotentCharacterValuesR2.uniformLengths k 1)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (chi : Irr (standardSU F K hquad (rank k 1)))
  (hAbove : Irr.LiesAbove (toGU F K hquad (rank k 1)) chi
    (unitaryRho h hb hJordan hGU F K L hquad e (rank k 1) (rank_pos Nat.one_pos) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam 1 Nat.one_pos hstable)))
  (hmult : characterInnerProduct
    (unitaryEta F K hquad k 1 p : unitaryUpper F K hquad k 1 → ℂ)
    ((chi : _ → ℂ) ∘ (unitaryUpper F K hquad k 1).subtype) = 1)

include hsep hlam hAbove in
theorem unitary_beta_field_lower :
    cyclotomicField (Nat.gcd k (Nat.card F + 1) /
      Nat.gcd (Nat.gcd k (Nat.card F + 1)) b.natAbs) ≤
      (unitaryBeta F K hquad k 1 p chi hmult).field := by
  obtain ⟨lam0, hs, hnormalized, hpacket⟩ :=
    SourceUniformNormalizationR6.unitary_exists_normalized_packet
      h hb hJordan hGU hsep F K L hquad e p ψ k hkp lam 1 Nat.one_pos hstable b hlam
  have ha0 : Irr.LiesAbove (toGU F K hquad (rank k 1)) chi
      (unitaryRho h hb hJordan hGU F K L hquad e (rank k 1) (rank_pos Nat.one_pos) p ψ
        (unitaryScalarLabel F L p ψ k hkp lam0 1 Nat.one_pos hs)) := by
    change chi ∈ unitaryPacket h hb hJordan hGU F K L hquad e
      (rank k 1) (rank_pos Nat.one_pos) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam0 1 Nat.one_pos hs)
    rw [← hpacket]
    exact hAbove
  have horiginal : Irr.LiesAbove
      (CenteredUnitaryUnipotentGenerationR3.specialUnitaryInclusion F K hquad
        (UniformStaircaseLengthsR2.lengths k 1))
      (VirtualFiberProduct.pullbackIrr (unitaryAmbientEquiv F K hquad k 1) chi)
      (SourceUniformBetaCentralR6.unitaryXi F L p ψ k hkp lam0 h hb hJordan
        K hquad e hGU hs) := by
    exact (unitary_liesAbove_iff F K hquad k 1 chi
      (unitaryRho h hb hJordan hGU F K L hquad e (rank k 1) (rank_pos Nat.one_pos) p ψ
        (unitaryScalarLabel F L p ψ k hkp lam0 1 Nat.one_pos hs))).mpr ha0
  have hlow := SourceUniformBetaFieldR6.unitary_beta_field F L p ψ k hkp lam0
    h hb hJordan b K hquad e hGU hs hnormalized
    (VirtualFiberProduct.pullbackIrr (unitaryAmbientEquiv F K hquad k 1) chi)
    (unitary_multiplicity F K hquad k 1 p chi hmult) horiginal
  exact hlow.trans (le_of_eq
    (OrdinaryUniformBetaCoordinatesR6.unitary_beta_field F K hquad k 1 p chi hmult))

variable (hk : 2 ≤ k) (hSU : BrauerRealisationInput (standardSU F K hquad (rank k 1)))
  (htotal : characterInnerProduct
    (unitaryEta F K hquad k 1 p : unitaryUpper F K hquad k 1 → ℂ)
    ((unitaryRho h hb hJordan hGU F K L hquad e (rank k 1) (rank_pos Nat.one_pos) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam 1 Nat.one_pos hstable)) ∘
      toGU F K hquad (rank k 1) ∘ (unitaryUpper F K hquad k 1).subtype) = 1)

include hsep hlam hAbove hk hSU htotal in
theorem unitary_beta_field_eq :
    (unitaryBeta F K hquad k 1 p chi hmult).field =
      cyclotomicField (Nat.gcd k (Nat.card F + 1) /
        Nat.gcd (Nat.gcd k (Nat.card F + 1)) b.natAbs) ⊔ cyclotomicField p := by
  apply le_antisymm
  · exact SourceUniformSelectedFieldsR6.unitary_beta_field_le
      h hb hJordan hGU hsep F K L hquad e p ψ k hkp hk lam 1 Nat.one_pos hstable
      hSU b hlam chi hAbove (unitary_realization_multiplicity F K hquad k 1 p chi hmult) htotal
  · exact sup_le (unitary_beta_field_lower
      h hb hJordan hGU hsep F K L hquad e p ψ k hkp lam hstable b hlam chi hAbove hmult)
      (unitary_beta_field_bounds F K hquad k 1 p chi hmult hk (by decide)).1
end Unitary

end Feit.SourceUniformCanonicalBetaFieldsR6
