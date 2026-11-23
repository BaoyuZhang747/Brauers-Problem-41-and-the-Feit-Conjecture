import Feit.MacdonaldLinearHCCanonicalProductR6
import Feit.MarkedLinearLeviCharactersR6

/-! The original marked canonical Levi character in the literal ordinary
induction product identity. The same psi and original lower labels are used;
the actual rank balance supplies the original ambient matrix dimension.
No coefficient, multiplicity, or marked-family value is assumed. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedLinearHCCanonicalValueR6
open FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open CommonBoundedLinearNumeratorR6 CommonBoundedLinearPrimaryR6
open MarkedLinearStandardProjectionR6 MultialphabetSymmetricCoordinatesR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

def productVector (l v n : ℕ) (hsize : 2*l+v=n)
    (α γ : LinearLabels F L l) (β : LinearLabels F L v) :
    space ℂ (FiniteScalarFrobeniusOrbitsR3.linearDegree F L (n := n)) n n :=
  ⟨(MacdonaldLinearHCStatementR6.tripleProduct _ n l v
    (vector F L n l (by omega) α) (vector F L n v (by omega) β)
    (vector F L n l (by omega) γ)).val, by
      simpa only [hsize] using (MacdonaldLinearHCStatementR6.tripleProduct _ n l v
        (vector F L n l (by omega) α) (vector F L n v (by omega) β)
        (vector F L n l (by omega) γ)).property⟩

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hHC : MacdonaldLinearHCStatementR6.ProductEvaluationStatement F L hJordan h hb)

include hs hHC in
theorem original_product_value (l v n : ℕ) (hsize : 2*l+v=n)
    (α γ : LinearLabels F L l) (β : LinearLabels F L v)
    (g : (Matrix (Fin n) (Fin n) F)ˣ) :
    evaluate F L hJordan n n le_rfl h hb (productVector F L l v n hsize α γ β) g =
      inducedCharacterFunction (standardParabolic F l v n hsize)
        (fun p =>
          GreenAllRankCharactersR6.linearFull h hb hJordan hGL F L l α
              (standardProjection F l v n hsize p).1 *
            GreenAllRankCharactersR6.linearFull h hb hJordan hGL F L v β
              (standardProjection F l v n hsize p).2.1 *
            GreenAllRankCharactersR6.linearFull h hb hJordan hGL F L l γ
              (standardProjection F l v n hsize p).2.2) g := by
  subst n
  exact MacdonaldLinearHCCanonicalProductR6.original_product_value
    h hb hs hJordan hGL F L hHC l v α γ β g

variable (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (Lambda mu : YoungDiagram)
  (lam : ActualSourceScalarLabelsR5.LinearScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)

local notation "ell" => MarkedScalarLabelsR6.outsideRank L (scalarFrobenius F L)
  (commonLevel n) n Lambda lam
local notation "mid" => MarkedScalarLabelsR6.middleRank L (scalarFrobenius F L)
  (commonLevel n) n Lambda mu lam
local notation "balance" => Eq.symm (MarkedScalarLabelsR6.rank_balance L (scalarFrobenius F L)
  (commonLevel n) n Lambda mu lam hdom)

def markedVector :
    space ℂ (FiniteScalarFrobeniusOrbitsR3.linearDegree F L (n := n)) n n :=
  productVector F L ell mid n balance
    (MarkedLowerDualLabelsR6.Linear.outside F L p psi n Lambda mu lam hdom)
    (MarkedLowerDualLabelsR6.Linear.outside F L p psi n Lambda mu lam hdom)
    (MarkedLowerDualLabelsR6.Linear.middle F L p psi n Lambda mu lam hdom)

include hs hHC in
theorem actual_induced_value (g : (Matrix (Fin n) (Fin n) F)ˣ) :
    evaluate F L hJordan n n le_rfl h hb
        (markedVector F L p psi n Lambda mu lam hdom) g =
      inducedCharacterFunction (standardParabolic F ell mid n balance)
        (fun q => MarkedLinearLeviCharactersR6.factorsCharacter
          h hb hJordan hGL F L p psi n Lambda mu lam hdom
          (standardProjection F ell mid n balance q)) g := by
  have he := original_product_value F L h hb hs hJordan hGL hHC ell mid n balance
    (MarkedLowerDualLabelsR6.Linear.outside F L p psi n Lambda mu lam hdom)
    (MarkedLowerDualLabelsR6.Linear.outside F L p psi n Lambda mu lam hdom)
    (MarkedLowerDualLabelsR6.Linear.middle F L p psi n Lambda mu lam hdom) g
  simpa only [MarkedLinearLeviCharactersR6.factorsCharacter_apply,
    MarkedLinearLeviCharactersR6.outsideCharacter,
    MarkedLinearLeviCharactersR6.middleCharacter, markedVector] using he

end Feit.MarkedLinearHCCanonicalValueR6
