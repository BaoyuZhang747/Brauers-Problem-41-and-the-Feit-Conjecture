import Feit.UnitaryPureHCLabelsR6
import Feit.MarkedUnitaryStandardHCR6

/-! PROPOSED closed universal pure GL_l(K)-to-GU_(2l) ordinary-HC identity.
This defines a Prop, not an inhabitant or axiom. The reference is Thiem--
Vinroot, Gelfand--Graev characters of the finite unitary groups, Theorem4.2
and its proof (arXiv math/0611010v1 pp19--20), with torus map on p17.

Every original own-rank GL label is allowed. The fold is the constructed
actual squared-orbit polynomial at a stable finite variable bound. The sum
uses the genuine full weighted Schur basis, original canonical GU labels,
and exactly the existing canonical GU sign. The same psi and quadratic
embedding remain fixed. The GU_0 factor is the actual trivial character.
Only positive outside rank is quantified; no mixed GU_v statement occurs.
Exact source/type review and root registration are required before use. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.UnitaryPureHCStatementR6
open UnitaryPureHCLabelsR6 FiniteTorusCharacterFourierR3
open FiniteUnitaryEigenKernelProfilesR3 BoundedPermutationOrbitsR3
open CenteredStandardUnitaryGroupR3 MarkedUnitaryParabolicSupplementR6
open MarkedUnitaryStandardHCR6

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)

local instance upperFinite (l : ℕ) :
    Finite (fixedTorus (inverseFrobenius F L) (2*level l)) :=
  (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L _
    (Nat.mul_pos (by decide) (FiniteTorusDualLabelsR3.commonLevel_pos (2*l)))).to_subtype
local instance upperOrbitFintype (l : ℕ) : Fintype (Orbits (upperPermutation F L l)) :=
  Fintype.ofFinite _
local instance finiteAmbient (n : ℕ) : Finite (standardGU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)

def lowerCharacter (l : ℕ) (alpha : LowerLabel F K L hquad e l) :
    Irr (Matrix (Fin l) (Fin l) K)ˣ := by
  letI : Algebra K L := QuadraticScalarFrobeniusR6.embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  exact GreenAllRankCharactersR6.linearFull h hb hJordan hGL K L l alpha

def inflated (l : ℕ) (alpha : LowerLabel F K L hquad e l)
    (q : standardParabolic F K hquad l 0) : ℂ :=
  lowerCharacter F K L hquad e h hb hJordan hGL l alpha
      (factorsProjection F K hquad l 0 q).1 *
    RankZeroCharacterFactorsR6.unitaryCharacter F K hquad
      (factorsProjection F K hquad l 0 q).2

theorem inflated_apply (l : ℕ) (alpha : LowerLabel F K L hquad e l)
    (q : standardParabolic F K hquad l 0) :
    inflated F K L hquad e h hb hJordan hGL l alpha q=
      lowerCharacter F K L hquad e h hb hJordan hGL l alpha
        (factorsProjection F K hquad l 0 q).1 := by
  rw [inflated,RankZeroCharacterFactorsR6.unitaryCharacter_apply,mul_one]

def coefficient (l : ℕ) (alpha : LowerLabel F K L hquad e l) (i : Index F L l) : ℂ :=
  (MultialphabetSchurBasisR6.basis h hb ht ℂ (orbitDegree (upperPermutation F L l))
    (2*l) (2*l) (FinitePointPartitionLabelsR6.orbitDegree_pos _)).repr
      (foldVector F K L hquad e p psi l alpha) i

def upperCharacter (l : ℕ) (i : Index F L l) : Irr (standardGU F K hquad (2*l)) :=
  GreenAllRankCharactersR6.unitaryFull h hb hJordan hGU F K L hquad e (2*l)
    (upperLabel F L p psi l i)

def canonicalSign (l : ℕ) (i : Index F L l) : ℂ :=
  (-1:ℂ)^FiniteDualSchurPolynomialsR3.unitarySignExponent F L (2*l)
    (upperLabel F L p psi l i)

/-- Source-shaped universal statement only; no inhabitant is supplied. -/
def PureInductionStatement : Prop :=
  ∀ (l : ℕ), 0<l → ∀ (alpha : LowerLabel F K L hquad e l)
    (g : standardGU F K hquad (2*l)),
    inducedCharacterFunction (standardParabolic F K hquad l 0)
      (inflated F K L hquad e h hb hJordan hGL l alpha) g =
    ((MultialphabetSchurBasisR6.basis h hb ht ℂ (orbitDegree (upperPermutation F L l))
      (2*l) (2*l) (FinitePointPartitionLabelsR6.orbitDegree_pos _)).repr
      (foldVector F K L hquad e p psi l alpha)).sum
      (fun i c => (-1:ℂ)^l * canonicalSign F L p psi l i * c *
        upperCharacter F K L hquad e p psi h hb hJordan hGU l i g)

end Feit.UnitaryPureHCStatementR6
