import Feit.CommonBoundedSourceFourierR6
import Feit.CommonBoundedLinearCanonicalR6
import Feit.ActualSourceScalarLabelsR5

/-! Every original source scalar label gives its actual canonical GL
character under the normalized evaluator after literal full-orbit Fourier
substitution. The original psi, usual transpose, and rank-zero character
are retained. This is independent of any marked multiplication coefficient. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.CommonBoundedSourceCanonicalR6
open ActualSourceScalarLabelsR5 FiniteMatrixPrimaryOrbitsR3
open FiniteTorusDualLabelsR3 FiniteScalarFrobeniusOrbitsR3

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (n : ℕ)

def vector (lam : LinearScalarLabels F L n) :
    MultialphabetSymmetricCoordinatesR3.space ℂ (linearDegree F L (n := n)) n n :=
  FiniteDualSchurPolynomialsR3.linearVector F L n (linearLabelsEquiv F L p psi n lam)

theorem vector_val (lam : LinearScalarLabels F L n) :
    (vector F L p psi n lam).val =
      CommonBoundedSourceFourierR6.product F L p psi (scalarFrobenius F L)
        (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L)
        (FiniteDualOrbitPowersR3.linear_power_conditions F)
        (fun d hd => (linear_finite_periodic F L d hd).to_subtype)
        (commonLevel n) (commonLevel_pos n) n n lam := by
  exact CommonBoundedSourceFourierR6.product_labelsEquiv F L p psi (scalarFrobenius F L)
    (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L)
    (FiniteDualOrbitPowersR3.linear_power_conditions F)
    (fun d hd => (linear_finite_periodic F L d hd).to_subtype)
    (commonLevel n) (commonLevel_pos n) n n le_rfl lam

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)

include hs in
theorem evaluate_canonical (lam : LinearScalarLabels F L n)
    (g : (Matrix (Fin n) (Fin n) F)ˣ) :
    CommonBoundedLinearPrimaryR6.evaluate F L hJordan n n le_rfl h hb
        (vector F L p psi n lam) g =
      GreenAllRankCharactersR6.linearFull h hb hJordan hGL F L n
        (linearLabelsEquiv F L p psi n lam) g :=
  CommonBoundedLinearCanonicalR6.evaluate_original_allRank h hb hJordan F L hs hGL
    n (linearLabelsEquiv F L p psi n lam) g

end Feit.CommonBoundedSourceCanonicalR6
