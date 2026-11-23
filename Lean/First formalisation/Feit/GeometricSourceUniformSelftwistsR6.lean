import Feit.FiniteSourceUniformCountR6
import Feit.OrdinaryUniformSelfTransposeR6
import Feit.GeometricSourceLabelConventionsR6

/-! Determinant selftwists of the actual uniform source character.
The literal original-lambda label is ordinary's proved uniform constructor.
A scalar fixes its actual canonical irreducible character precisely when
its kth power is one; the full determinant-selftwist count is gcd(k,q-epsilon).
The separate actual restriction-constituent counts are already proved in
FiniteSourceUniformCountR6 and are not repeated here.

For the manuscript interpretation, every local partition of these exact
labels is proved self-transpose in OrdinaryUniformSelfTransposeR6. The
separately registered restricted SFV Section 2B/Remark 2.2 association then
applies, with the original psi, lambda and GU embedding e. That source
association retains the inherited full finite/stable characteristic-map
qualification. These kernel theorems introduce no arbitrary rho equality
premise, no new input and no geometric cohomology construction. Individual
constituent fields and the matched-pair conclusion remain separate. -/

noncomputable section
namespace Feit.GeometricSourceUniformSelftwistsR6
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaCharactersR4
open FullGreenFormulaClassificationInputR5 NilpotentJordanBasisInputR3
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ActualSourceScalarLabelsR5 DeterminantTorusCharactersR5

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : LinearCharacterFormulaInput h hb hJordan)
  (hsep : LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ) (a : ℕ) (ha : 0 < a)
  (hstable : Stable (scalarFrobenius F L) k lam)

include hsep in
theorem linear_selftwist_iff (c : fixedTorus (scalarFrobenius F L) 1) :
    (linearCharacter h hb hJordan hGL F L (rank k a) (rank_pos ha)
      (linearDualLabel F L p ψ k hkp lam a ha hstable)).twist
        (linearLine F L (Fin (rank k a)) (linearPairing F L p ψ 1 Nat.one_pos c)) =
      linearCharacter h hb hJordan hGL F L (rank k a) (rank_pos ha)
        (linearDualLabel F L p ψ k hkp lam a ha hstable) ↔ c.val ^ k = 1 :=
  (SourceScalarCharacterSelftwistsR5.linear_scalar_selftwist_iff
    h hb hJordan hGL hsep F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam a ha hstable) c).trans
    (FiniteSourceUniformCountR6.linear_scalar_fixed_iff F L p ψ k hkp lam a ha hstable c)

include hsep in
theorem linear_selftwists_card :
    Nat.card {ell : Characters (scalarFrobenius F L) 1 ℂ //
      (linearCharacter h hb hJordan hGL F L (rank k a) (rank_pos ha)
        (linearDualLabel F L p ψ k hkp lam a ha hstable)).twist
          (linearLine F L (Fin (rank k a)) ell) =
        linearCharacter h hb hJordan hGL F L (rank k a) (rank_pos ha)
          (linearDualLabel F L p ψ k hkp lam a ha hstable)} =
      Nat.gcd k (Nat.card F - 1) :=
  (SourceScalarCharacterSelftwistsR5.linear_selftwists_card
    h hb hJordan hGL hsep F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam a ha hstable)).symm.trans
    (FiniteSourceUniformCountR6.linear_stabilizers_card F L p ψ k hkp lam a ha hstable)
end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ) (a : ℕ) (ha : 0 < a)
  (hstable : Stable (inverseFrobenius F L) k lam)

include hsep in
theorem unitary_selftwist_iff (c : fixedTorus (inverseFrobenius F L) 1) :
    (unitaryCharacter h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha)
      (unitaryDualLabel F L p ψ k hkp lam a ha hstable)).twist
        (unitaryLine F K L hquad e (rank k a) (unitaryPairing F L p ψ 1 Nat.one_pos c)) =
      unitaryCharacter h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha)
        (unitaryDualLabel F L p ψ k hkp lam a ha hstable) ↔ c.val ^ k = 1 :=
  (SourceScalarCharacterSelftwistsR5.unitary_scalar_selftwist_iff
    h hb hJordan hGU hsep F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable) c).trans
    (FiniteSourceUniformCountR6.unitary_scalar_fixed_iff F L p ψ k hkp lam a ha hstable c)

include hsep in
theorem unitary_selftwists_card :
    Nat.card {ell : Characters (inverseFrobenius F L) 1 ℂ //
      (unitaryCharacter h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha)
        (unitaryDualLabel F L p ψ k hkp lam a ha hstable)).twist
          (unitaryLine F K L hquad e (rank k a) ell) =
        unitaryCharacter h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha)
          (unitaryDualLabel F L p ψ k hkp lam a ha hstable)} =
      Nat.gcd k (Nat.card F + 1) :=
  (SourceScalarCharacterSelftwistsR5.unitary_selftwists_card
    h hb hJordan hGU hsep F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)).symm.trans
    (FiniteSourceUniformCountR6.unitary_stabilizers_card F L p ψ k hkp lam a ha hstable)
end Unitary

end Feit.GeometricSourceUniformSelftwistsR6
