import Feit.DeterminantRestrictionPacketsR5
import Feit.SourceScalarCharacterSelftwistsR5

/-! Actual restriction-packet equality in the fixed-psi source coordinates.
This is the semantic packet step needed by round08 unequal_staircases.tex
76--91 (Eq. 6.3) and uniform_staircases.tex 33--52. The R5 cyclic-quotient
packet theorem supplies a genuine determinant character; the same fixed psi
turns that character into a scalar in the actual degree-one fixed torus.
No packet criterion, manuscript coset identification, or constituent-field
conclusion is supplied as an input. Formula existence and the separately
approved formula injectivity retain their original explicit boundaries. -/

noncomputable section
namespace Feit.SourcePacketCriterionR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaCharactersR4
open FullGreenFormulaClassificationInputR5 FullGreenCharacterInjectivityR5
open FullGreenCharacterDeterminantR5 DeterminantTorusCharactersR5
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ActualSourceScalarLabelsR5 NilpotentJordanBasisInputR3
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open CenteredUnitaryScalarCentralizerR3 StandardUnitaryDeterminantQuotientR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : LinearCharacterFormulaInput h hb hJordan)
  (hsep : LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (n : ℕ) (hn : 0 < n) (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)

/-- The actual canonical irreducible associated to the same fixed-psi scalar label. -/
abbrev linearRho (lam : LinearScalarLabels F L n) :=
  linearCharacter h hb hJordan hGL F L n hn (linearLabelsEquiv F L p ψ n lam)

/-- The set of actual irreducible constituents under the literal SL inclusion. -/
def linearPacket (lam : LinearScalarLabels F L n) :
    Set (Irr (Matrix.SpecialLinearGroup (Fin n) F)) :=
  {θ | Irr.LiesAbove Matrix.SpecialLinearGroup.toGL θ
    (linearRho h hb hJordan hGL F L n hn p ψ lam)}

include hsep in
theorem linear_packets_eq_iff_scalar (lam mu : LinearScalarLabels F L n) :
    linearPacket h hb hJordan hGL F L n hn p ψ lam =
        linearPacket h hb hJordan hGL F L n hn p ψ mu ↔
      ∃ c : fixedTorus (scalarFrobenius F L) 1,
        mu = linearScalarAction F L p ψ n c lam := by
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [linearPacket, linearPacket,
    DeterminantRestrictionPacketsR5.packets_eq_iff_determinant_twist
      Matrix.GeneralLinearGroup.det Matrix.SpecialLinearGroup.toGL
      Matrix.SpecialLinearGroup.toGL_injective
      (GeneralLinearDeterminantQuotientR3.determinant_ker F (Fin n))
      Matrix.GeneralLinearGroup.det_surjective]
  constructor
  · rintro ⟨ell, he⟩
    obtain ⟨eta, rfl⟩ := (linearCharactersEquiv F L).surjective ell
    obtain ⟨c, rfl⟩ := (linearPairing F L p ψ 1 Nat.one_pos).surjective eta
    refine ⟨c, (linearLabelsEquiv F L p ψ n).injective ?_⟩
    apply (linearCharacter_injective h hb hJordan hGL hsep F L n hn)
    rw [linearLabelsEquiv_scalar, linearCharacter_twist]
    exact he
  · rintro ⟨c, rfl⟩
    refine ⟨linearCharactersEquiv F L (linearPairing F L p ψ 1 Nat.one_pos c), ?_⟩
    change linearCharacter h hb hJordan hGL F L n hn
        (linearLabelsEquiv F L p ψ n (linearScalarAction F L p ψ n c lam)) = _
    rw [linearLabelsEquiv_scalar, linearCharacter_twist]
    rfl

end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (n : ℕ) (hn : 0 < n) (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)

local instance : Finite (standardGU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local instance : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local instance : IsCyclic (normOneUnits F K hquad) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

abbrev unitaryRho (lam : UnitaryScalarLabels F L n) :=
  unitaryCharacter h hb hJordan hGU F K L hquad e n hn
    (unitaryLabelsEquiv F L p ψ n lam)

/-- The set of actual irreducible constituents under the literal SU inclusion. -/
def unitaryPacket (lam : UnitaryScalarLabels F L n) :
    Set (Irr (standardSU F K hquad n)) :=
  {θ | Irr.LiesAbove (toGU F K hquad n) θ
    (unitaryRho h hb hJordan hGU F K L hquad e n hn p ψ lam)}

include hsep in
theorem unitary_packets_eq_iff_scalar (lam mu : UnitaryScalarLabels F L n) :
    unitaryPacket h hb hJordan hGU F K L hquad e n hn p ψ lam =
        unitaryPacket h hb hJordan hGU F K L hquad e n hn p ψ mu ↔
      ∃ c : fixedTorus (inverseFrobenius F L) 1,
        mu = unitaryScalarAction F L p ψ n c lam := by
  rw [unitaryPacket, unitaryPacket,
    DeterminantRestrictionPacketsR5.packets_eq_iff_determinant_twist
      (determinantHom F K hquad n) (toGU F K hquad n)
      (UnitaryDeterminantRestrictionR4.toGU_injective F K hquad n)
      (determinantHom_ker F K hquad n) (determinantHom_surjective F K hquad n hn)]
  constructor
  · rintro ⟨ell, he⟩
    obtain ⟨eta, rfl⟩ := (unitaryCharactersEquiv F K L hquad e).surjective ell
    obtain ⟨c, rfl⟩ := (unitaryPairing F L p ψ 1 Nat.one_pos).surjective eta
    refine ⟨c, (unitaryLabelsEquiv F L p ψ n).injective ?_⟩
    apply (unitaryCharacter_injective h hb hJordan hGU hsep F K L hquad e n hn)
    rw [unitaryLabelsEquiv_scalar, unitaryCharacter_twist]
    exact he
  · rintro ⟨c, rfl⟩
    refine ⟨unitaryCharactersEquiv F K L hquad e
      (unitaryPairing F L p ψ 1 Nat.one_pos c), ?_⟩
    change unitaryCharacter h hb hJordan hGU F K L hquad e n hn
        (unitaryLabelsEquiv F L p ψ n (unitaryScalarAction F L p ψ n c lam)) = _
    rw [unitaryLabelsEquiv_scalar, unitaryCharacter_twist]
    rfl

end Unitary
end Feit.SourcePacketCriterionR6
