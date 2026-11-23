import Feit.UnitaryMixedHCOperatorStatementR6

/-! Actual mixed ordinary-HC pairings from the precisely registered old
universal operator identity. The coefficient is the actual genuine basis
coordinate, with the canonical GU sign retained. No marked value or
multiplicity hypothesis, pure formula, or new literature input is used. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.UnitaryMixedHCPairingR6
open UnitaryMixedHCOperatorStatementR6 UnitaryCommonCharacterCoordinatesR6
open UnitaryCommonSchurLabelsR6 UnitaryPureHCLabelsR6 FiniteTorusDualLabelsR3
open CenteredStandardUnitaryGroupR3 MarkedUnitaryParabolicSupplementR6
variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)

local instance finiteAmbient (n : ℕ) : Finite (standardGU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance


variable (hsep : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
  (hMixed : MixedInductionStatement F K L hquad e p psi h hb ht hJordan hGL hGU)
  (l v : ℕ) (hl : 0<l) (alpha : LowerLabel F K L hquad e l)
  (beta : UnitaryLabels F L v)

include hMixed hl in
theorem character_evaluation :
    inducedCharacterFunction (standardParabolic F K hquad l v)
      (inflated F K L hquad e h hb hJordan hGL hGU l v alpha beta) =
    evaluation F K L hquad e p psi h hb ht hJordan hGU (2*l+v) (2*l+v) le_rfl
      (mixedVector F K L hquad e p psi h hb ht hJordan hGL hGU l v alpha beta) := by
  funext g
  exact hMixed l hl v alpha beta g

include hsep hMixed hl in
theorem pairing_index (i : UnitaryCommonSchurLabelsR6.Index F L (2*l+v) (2*l+v)) :
    characterInnerProduct
      (character F K L hquad e p psi h hb hJordan hGU (2*l+v) (2*l+v) le_rfl i)
      (inducedCharacterFunction (standardParabolic F K hquad l v)
        (inflated F K L hquad e h hb hJordan hGL hGU l v alpha beta)) =
    sign F L p psi (2*l+v) (2*l+v) le_rfl i *
      (basis F L h hb ht (2*l+v) (2*l+v)).repr
        (mixedVector F K L hquad e p psi h hb ht hJordan hGL hGU l v alpha beta) i := by
  rw [character_evaluation F K L hquad e p psi h hb ht hJordan hGL hGU hMixed l v hl alpha beta]
  exact SignedCharacterCoordinatesR6.evaluation_pairing _ _ _
    (character_injective F K L hquad e p psi h hb hJordan hGU (2*l+v) (2*l+v) le_rfl hsep) _ i

include hsep hMixed hl in
theorem pairing_label (lam : UnitaryLabels F L (2*l+v)) :
    characterInnerProduct
      (GreenAllRankCharactersR6.unitaryFull h hb hJordan hGU F K L hquad e (2*l+v) lam)
      (inducedCharacterFunction (standardParabolic F K hquad l v)
        (inflated F K L hquad e h hb hJordan hGL hGU l v alpha beta)) =
    sign F L p psi (2*l+v) (2*l+v) le_rfl
      ((labelEquiv F L p psi (2*l+v) (2*l+v) le_rfl).symm lam) *
      (basis F L h hb ht (2*l+v) (2*l+v)).repr
        (mixedVector F K L hquad e p psi h hb ht hJordan hGL hGU l v alpha beta)
        ((labelEquiv F L p psi (2*l+v) (2*l+v) le_rfl).symm lam) := by
  simpa only [character,Equiv.apply_symm_apply] using
    pairing_index F K L hquad e p psi h hb ht hJordan hGL hGU hsep hMixed l v hl alpha beta
      ((labelEquiv F L p psi (2*l+v) (2*l+v) le_rfl).symm lam)

end Feit.UnitaryMixedHCPairingR6
