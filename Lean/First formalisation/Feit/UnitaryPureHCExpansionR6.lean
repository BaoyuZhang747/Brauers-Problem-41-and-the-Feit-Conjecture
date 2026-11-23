import Feit.UnitaryPureHCStatementR6
import Feit.GreenAllRankActionsR6
import Feit.OrdinaryFiniteCharacterExpansionR6

/-! The registered universal pure unitary HC identity yields the literal
finite canonical-character expansion and its actual ordinary pairings.
All upper labels are the same-psi own-rank labels of the stated fold.
The canonical sign is retained exactly. No marked coefficient is assumed. -/
noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.UnitaryPureHCExpansionR6
open UnitaryPureHCLabelsR6 UnitaryPureHCStatementR6
open CenteredStandardUnitaryGroupR3 MarkedUnitaryParabolicSupplementR6
open FiniteTorusCharacterFourierR3 FiniteUnitaryEigenKernelProfilesR3 BoundedPermutationOrbitsR3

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
  (hsep : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
  (hHC : PureInductionStatement F K L hquad e p psi h hb ht hJordan hGL hGU)
  (l : ℕ)

local instance finiteAmbient (n : ℕ) : Finite (standardGU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance upperFinite : Finite (fixedTorus (inverseFrobenius F L) (2*level l)) :=
  (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L _
    (Nat.mul_pos (by decide) (FiniteTorusDualLabelsR3.commonLevel_pos (2*l)))).to_subtype
local instance orbitFintype : Fintype (Orbits (upperPermutation F L l)) := Fintype.ofFinite _
local instance indexFintype : Fintype (Index F L l) := Fintype.ofFinite _

include hsep in
theorem upper_injective : Function.Injective
    (upperCharacter F K L hquad e p psi h hb hJordan hGU l) := by
  intro i j he
  apply upperLabel_injective F L p psi l
  exact GreenAllRankActionsR6.unitaryFull_injective h hb hJordan hGU F K L hquad e hsep (2*l) he

include hHC in
theorem character_expansion (hl : 0<l) (alpha : LowerLabel F K L hquad e l) :
    inducedCharacterFunction (standardParabolic F K hquad l 0)
      (inflated F K L hquad e h hb hJordan hGL l alpha)=
      fun g => ∑i : Index F L l,
        ((-1:ℂ)^l * canonicalSign F L p psi l i *
          coefficient F K L hquad e p psi h hb ht l alpha i) *
          upperCharacter F K L hquad e p psi h hb hJordan hGU l i g := by
  funext g
  rw [hHC l hl alpha g,Finsupp.sum_fintype _ _ (fun _ => by simp)]
  rfl

include hHC hsep in
theorem pairing_index (hl : 0<l) (alpha : LowerLabel F K L hquad e l) (i : Index F L l) :
    characterInnerProduct
      (upperCharacter F K L hquad e p psi h hb hJordan hGU l i : _ → ℂ)
      (inducedCharacterFunction (standardParabolic F K hquad l 0)
        (inflated F K L hquad e h hb hJordan hGL l alpha))=
        (-1:ℂ)^l * canonicalSign F L p psi l i *
          coefficient F K L hquad e p psi h hb ht l alpha i :=
  OrdinaryFiniteCharacterExpansionR6.pairing_of_expansion
    (upperCharacter F K L hquad e p psi h hb hJordan hGU l)
    (upper_injective F K L hquad e p psi h hb hJordan hGU hsep l) _ _
    (character_expansion F K L hquad e p psi h hb ht hJordan hGL hGU hHC l hl alpha) i

end Feit.UnitaryPureHCExpansionR6
