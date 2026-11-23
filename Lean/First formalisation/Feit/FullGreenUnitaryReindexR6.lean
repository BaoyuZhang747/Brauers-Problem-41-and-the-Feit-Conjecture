import Feit.SourceSingleStringFullGreenR6

/-! The original centered GU character evaluates as the genuine standard
Green formula through its unchanged Gram isometry. The final finite-rank
reindexing and dual-label cast are transported by their literal size equality.
No character-comparison or primary-index equality is supplied as a premise. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.FullGreenUnitaryReindexR6
open CenteredUnitaryFiltrationR2 CenteredStandardUnitaryGroupR3
open FiniteTorusDualLabelsR3

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (n : ℕ) (hn : 0<n) (hsize : (∑s,lengths s)=n)

theorem originalCharacter_apply (label : UnitaryLabels F L n)
    (g : unitarySubgroup F K hquad lengths) :
    SourceSingleStringFullGreenR6.unitaryCharacter F K hquad lengths n hsize
      h hb hJordan hGU L e hn label g =
      FiniteDualGreenMatrixValuesR4.unitaryValue h hb F K L hquad e hJordan
        (∑s,lengths s) (cast (congrArg (UnitaryLabels F L) hsize.symm) label)
          (standardUnitaryEquiv F K hquad lengths g) := by
  subst n
  rw [SourceSingleStringFullGreenR6.unitaryCharacter, VirtualFiberProduct.pullbackIrr_apply,
    FullGreenFormulaCharactersR4.unitaryCharacter_apply]
  have he : SourceSingleStringFullGreenR6.unitaryAmbientEquiv F K hquad lengths
      (∑s,lengths s) rfl g = standardUnitaryEquiv F K hquad lengths g := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    rfl
  rw [he]
  rfl

end Feit.FullGreenUnitaryReindexR6
