import Feit.CommonBoundedLinearNumeratorR6
import Feit.MacdonaldLinearHCStatementR6

/-! Actual canonical lower-character specialization of the exact registered
Macdonald pointwise product statement. The genuine original lower labels,
full Fourier numerators and every rank-zero factor are retained. This is an
ordinary induced class-function identity, not a marked coefficient claim. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MacdonaldLinearHCCanonicalProductR6
open FiniteTorusDualLabelsR3 CommonBoundedLinearNumeratorR6
open CommonBoundedLinearPrimaryR6 MarkedLinearStandardProjectionR6

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (hHC : MacdonaldLinearHCStatementR6.ProductEvaluationStatement F L hJordan h hb)

include hs hHC in
theorem original_product_value (l v : ℕ)
    (α γ : LinearLabels F L l) (β : LinearLabels F L v)
    (g : (Matrix (Fin (2*l+v)) (Fin (2*l+v)) F)ˣ) :
    evaluate F L hJordan (2*l+v) (2*l+v) le_rfl h hb
      (MacdonaldLinearHCStatementR6.tripleProduct _ (2*l+v) l v
        (vector F L (2*l+v) l (by omega) α)
        (vector F L (2*l+v) v (by omega) β)
        (vector F L (2*l+v) l (by omega) γ)) g =
    inducedCharacterFunction (standardParabolic F l v (2*l+v) rfl)
      (fun p =>
        GreenAllRankCharactersR6.linearFull h hb hJordan hGL F L l α
            (standardProjection F l v (2*l+v) rfl p).1 *
          GreenAllRankCharactersR6.linearFull h hb hJordan hGL F L v β
            (standardProjection F l v (2*l+v) rfl p).2.1 *
          GreenAllRankCharactersR6.linearFull h hb hJordan hGL F L l γ
            (standardProjection F l v (2*l+v) rfl p).2.2) g := by
  have he := hHC l v (vector F L (2*l+v) l (by omega) α)
    (vector F L (2*l+v) v (by omega) β) (vector F L (2*l+v) l (by omega) γ) g
  rw [he]
  congr 1
  funext p
  unfold MacdonaldLinearHCStatementR6.inflatedProduct
  rw [evaluate_canonical F L (2*l+v) l (by omega) h hb hs hJordan hGL,
    evaluate_canonical F L (2*l+v) v (by omega) h hb hs hJordan hGL,
    evaluate_canonical F L (2*l+v) l (by omega) h hb hs hJordan hGL]

end Feit.MacdonaldLinearHCCanonicalProductR6
