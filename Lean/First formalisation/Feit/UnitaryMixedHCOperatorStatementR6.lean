import Feit.UnitaryCommonZeroCoordinatesR6
import Feit.UnitaryPureHCStatementR6

/-! PROPOSED universal mixed ordinary-HC operator compatibility.
This is a closed Prop only, with no inhabitant or axiom. It is the actual
operator consequence of Digne--Michel (1987), Cor7.10 and Prop2.2(d),
Digne--Michel (2020), Prop9.1.8 and the rational-parabolic identification
on p139, and Thiem--Vinroot (2007), Cor4.1/4.2. The latter characteristic
normalization, rather than DM's alternate torus normalization, is retained.

The actual rational parabolic is ordered (l,v,l). For the published
transitivity argument one groups the two outer blocks, chooses compatible
algebraic parabolics of types (2l,v) and (l,l,v) in that reordered basis,
and uses parabolic independence for the SAME rational paired GL_l(K) x GU_v
Levi. One must not identify that auxiliary parabolic with the original one.

Both sides below are constructed finite objects: actual ordinary induction,
actual canonical characters, genuine signed character coordinates and
literal polynomial multiplication on one same-psi common torus. The pure
induced function itself occurs on the right. No Fold polynomial, marked
label, coefficient, multiplicity, selftwist, or field conclusion is assumed.
Final exact source/independent review and root registration precede use. -/

noncomputable section
open scoped Classical
namespace Feit.UnitaryMixedHCOperatorStatementR6
open UnitaryCommonCharacterCoordinatesR6 UnitaryCommonSchurLabelsR6
open UnitaryPureHCLabelsR6 FiniteTorusDualLabelsR3
open CenteredStandardUnitaryGroupR3 MarkedUnitaryParabolicSupplementR6
open MarkedUnitaryStandardHCR6 BoundedPermutationOrbitsR3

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

def middleCharacter (v : ℕ) (beta : UnitaryLabels F L v) : Irr (standardGU F K hquad v) :=
  GreenAllRankCharactersR6.unitaryFull h hb hJordan hGU F K L hquad e v beta

def inflated (l v : ℕ) (alpha : LowerLabel F K L hquad e l)
    (beta : UnitaryLabels F L v) (q : standardParabolic F K hquad l v) : ℂ :=
  UnitaryPureHCStatementR6.lowerCharacter F K L hquad e h hb hJordan hGL l alpha
      (factorsProjection F K hquad l v q).1 *
    middleCharacter F K L hquad e h hb hJordan hGU v beta
      (factorsProjection F K hquad l v q).2

theorem inflated_zero (l : ℕ) (alpha : LowerLabel F K L hquad e l)
    (beta : UnitaryLabels F L 0) (q : standardParabolic F K hquad l 0) :
    inflated F K L hquad e h hb hJordan hGL hGU l 0 alpha beta q =
      UnitaryPureHCStatementR6.inflated F K L hquad e h hb hJordan hGL l alpha q := by
  rw [inflated, middleCharacter, GreenAllRankCharactersR6.unitaryFull_zero_apply,
    mul_one, UnitaryPureHCStatementR6.inflated_apply]

def pureInduced (l : ℕ) (alpha : LowerLabel F K L hquad e l) :
    standardGU F K hquad (2*l) → ℂ :=
  inducedCharacterFunction (standardParabolic F K hquad l 0)
    (UnitaryPureHCStatementR6.inflated F K L hquad e h hb hJordan hGL l alpha)

def mixedVector (l v : ℕ) (alpha : LowerLabel F K L hquad e l)
    (beta : UnitaryLabels F L v) : Space F L (2*l+v) (2*l+v) :=
  MultialphabetSymmetricMultiplicationR6.mul ℂ
    (orbitDegree (UnitaryCommonSchurLabelsR6.permutation F L (2*l+v))) (2*l+v)
    (coordinates F K L hquad e p psi h hb ht hJordan hGU (2*l+v) (2*l)
      (Nat.le_add_right _ _) (pureInduced F K L hquad e h hb hJordan hGL l alpha))
    (coordinates F K L hquad e p psi h hb ht hJordan hGU (2*l+v) v
      (Nat.le_add_left _ _) (middleCharacter F K L hquad e h hb hJordan hGU v beta))

/-- Proposed universal operator identity only; no inhabitant is supplied. -/
def MixedInductionStatement : Prop :=
  ∀ (l : ℕ), 0<l → ∀ (v : ℕ) (alpha : LowerLabel F K L hquad e l)
    (beta : UnitaryLabels F L v) (g : standardGU F K hquad (2*l+v)),
    inducedCharacterFunction (standardParabolic F K hquad l v)
      (inflated F K L hquad e h hb hJordan hGL hGU l v alpha beta) g =
    evaluation F K L hquad e p psi h hb ht hJordan hGU (2*l+v) (2*l+v) le_rfl
      (mixedVector F K L hquad e p psi h hb ht hJordan hGL hGU l v alpha beta) g

end Feit.UnitaryMixedHCOperatorStatementR6
