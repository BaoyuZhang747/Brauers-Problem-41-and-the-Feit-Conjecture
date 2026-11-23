import Feit.SourceSingleStringCentralValueR6
import Feit.FullGreenScalarValuesR6
import Feit.StandardLinearInductionR3
import Feit.CenteredStandardUnitaryGroupR3

/-! The fixed full-Green character, in the original centered coordinates,
gives the selected one-string beta value. The ambient character is an actual
pullback of the canonical character; no character value is supplied as a
hypothesis. Both actual matrix changes of coordinates preserve scalar matrices.
The remaining source eigenvalue-product and primitive-root identification is
separate from this transport. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

namespace Feit.SourceSingleStringFullGreenR6
open CenteredJordanSumR2 FullGreenFormulaCharactersR4 FullGreenCharacterFormulaInputR4
open FullGreenScalarValuesR6 FiniteTorusDualLabelsR3 DeterminantScalarTorusR5
open CenteredStandardUnitaryGroupR3 CenteredUnitaryScalarCentralizerR3
open CenteredUnitaryFiltrationR2 CenteredUnitaryTransvectionsR3
open CenteredUnitaryUnipotentGenerationR3

theorem unitReindex_scalar {I J K : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Field K] (e : I ≃ J) (x : Kˣ) :
    HermitianIsometryGroupEquivR3.unitReindex e (Matrix.GeneralLinearGroup.scalar I x) =
      Matrix.GeneralLinearGroup.scalar J x := by
  apply Units.ext
  ext i j
  simp [HermitianIsometryGroupEquivR3.unitReindex, Matrix.reindexRingEquiv,
    Matrix.reindex_apply, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_apply, e.symm.injective.eq_iff]

section Linear
variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : LinearCharacterFormulaInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (n : ℕ) (hn : 0 < n) (hsize : ∑ s, lengths s = n)
  (label : LinearLabels F L n)

def linearCharacter : Irr ((Matrix (Index lengths) (Index lengths) F)ˣ) :=
  VirtualFiberProduct.pullbackIrr (StandardLinearInductionR3.ambientEquiv F lengths n hsize)
    (FullGreenFormulaCharactersR4.linearCharacter h hb hJordan hGL F L n hn label)

variable [Subsingleton S] (s₀ : S) (x : Fˣ)

omit [Finite F] in
theorem linearScalar_image :
    StandardLinearInductionR3.ambientEquiv F lengths n hsize
      (CenteredLinearScalarElementR5.scalarHom F lengths s₀ x) =
      Matrix.GeneralLinearGroup.scalar (Fin n) x := by
  rw [SourceSingleStringCentralValueR6.Linear.scalarHom_eq_scalar]
  exact unitReindex_scalar (StandardLinearInductionR3.indexEquiv lengths n hsize) x

theorem linearCharacter_scalar :
    linearCharacter h hb hJordan hGL F L lengths n hn hsize label
      (CenteredLinearScalarElementR5.scalarHom F lengths s₀ x) =
      linearWeight F L n (linearUnitsEquiv F L x) label *
        (linearCharacter h hb hJordan hGL F L lengths n hn hsize label).degree := by
  simp only [linearCharacter, VirtualFiberProduct.pullbackIrr_apply,
    VirtualFiberProduct.pullbackIrr_degree, linearScalar_image]
  exact FullGreenScalarValuesR6.linearCharacter_scalar h hb hJordan hGL F L n hn label x

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (hx : x ^ lengths s₀ = 1)
  (χ : Irr (Matrix.SpecialLinearGroup (Index lengths) F))
  (hχ : characterInnerProduct
    (SourceLinearStaircaseIsotypicR3.eta F lengths p : SourceLinearStaircaseIsotypicR3.upper F lengths → ℂ)
    ((χ : Matrix.SpecialLinearGroup (Index lengths) F → ℂ) ∘
      (SourceLinearStaircaseIsotypicR3.upper F lengths).subtype) = 1)
  (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL χ
    (linearCharacter h hb hJordan hGL F L lengths n hn hsize label))

include hAbove in
theorem linear_beta_value :
    SourceLinearStaircaseIsotypicR3.beta F lengths p χ hχ
      (CenteredLinearScalarElementR5.lowerElement F lengths s₀ p x hx) =
      SourceLinearStaircaseIsotypicR3.beta F lengths p χ hχ 1 *
        linearWeight F L n (linearUnitsEquiv F L x) label := by
  rw [SourceSingleStringCentralValueR6.Linear.beta_central_ratio F lengths s₀ x p hx χ
    (linearCharacter h hb hJordan hGL F L lengths n hn hsize label) hχ hAbove,
    linearCharacter_scalar]
  congr 1
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr
    (linearCharacter h hb hJordan hGL F L lengths n hn hsize label).degree_pos.ne')

end Linear

section Unitary
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (n : ℕ) (hsize : ∑ s, lengths s = n)

def unitaryAmbientEquiv : unitarySubgroup F K hquad lengths ≃* standardGU F K hquad n :=
  (standardUnitaryEquiv F K hquad lengths).trans
    (HermitianIsometryGroupEquivR3.standardReindexEquiv (finCongr hsize)
      (QuadraticFiniteFieldTraceOneR2.sigma F K hquad).toRingEquiv)

variable [Subsingleton S] (s₀ : S) (hp : ∀ s, 0 < lengths s)
  (x : normOneUnits F K hquad) (hx : x ^ lengths s₀ = 1)

theorem unitaryScalar_image :
    unitaryAmbientEquiv F K hquad lengths n hsize
      (specialUnitaryInclusion F K hquad lengths
        (CenteredUnitaryScalarElementR5.special F K hquad lengths s₀ hp x hx)) =
      ScalarPrimaryIndicesR6.standardScalar F K hquad n x := by
  apply Subtype.ext
  change HermitianIsometryGroupEquivR3.unitReindex (finCongr hsize)
    ((standardUnitaryEquiv F K hquad lengths
      (specialUnitaryInclusion F K hquad lengths
        (CenteredUnitaryScalarElementR5.special F K hquad lengths s₀ hp x hx))).val) = _
  rw [standardUnitaryEquiv_val]
  change HermitianIsometryGroupEquivR3.unitReindex (finCongr hsize)
    (HermitianIsometryGroupEquivR3.unitReindex (standardIndexEquiv lengths)
      ((CenteredHermitianStandardIsometryR3.sourceIsometry F K hquad lengths)⁻¹ *
        CenteredUnitaryScalarElementR5.scalarHom F K hquad lengths s₀ x *
        CenteredHermitianStandardIsometryR3.sourceIsometry F K hquad lengths)) = _
  rw [SourceSingleStringCentralValueR6.Unitary.scalarHom_eq_scalar,
    (Matrix.GeneralLinearGroup.scalar_commute x.val _).symm,
    mul_assoc, inv_mul_cancel, mul_one, unitReindex_scalar, unitReindex_scalar]
  rfl

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (L : Type) [Field L] [IsAlgClosed L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (e : K →ₐ[F] L) (hn : 0 < n) (label : UnitaryLabels F L n)

def unitaryCharacter : Irr (unitarySubgroup F K hquad lengths) :=
  VirtualFiberProduct.pullbackIrr (unitaryAmbientEquiv F K hquad lengths n hsize)
    (FullGreenFormulaCharactersR4.unitaryCharacter h hb hJordan hGU F K L hquad e n hn label)

theorem unitaryCharacter_scalar :
    unitaryCharacter F K hquad lengths n hsize h hb hJordan hGU L e hn label
      (specialUnitaryInclusion F K hquad lengths
        (CenteredUnitaryScalarElementR5.special F K hquad lengths s₀ hp x hx)) =
      unitaryWeight F L n (unitaryUnitsEquiv F L K hquad e x) label *
        (unitaryCharacter F K hquad lengths n hsize h hb hJordan hGU L e hn label).degree := by
  simp only [unitaryCharacter, VirtualFiberProduct.pullbackIrr_apply,
    VirtualFiberProduct.pullbackIrr_degree, unitaryScalar_image]
  exact FullGreenScalarValuesR6.unitaryCharacter_scalar h hb hJordan hGU F K L hquad e n hn label x

local instance : Finite (specialUnitarySubgroup F K hquad lengths) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (χ : Irr (specialUnitarySubgroup F K hquad lengths))
  (hχ : characterInnerProduct
    (SourceUnitaryStaircaseIsotypicR3.eta F K hquad lengths p :
      SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths → ℂ)
    ((χ : specialUnitarySubgroup F K hquad lengths → ℂ) ∘
      (SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths).subtype) = 1)
  (hAbove : Irr.LiesAbove (specialUnitaryInclusion F K hquad lengths) χ
    (unitaryCharacter F K hquad lengths n hsize h hb hJordan hGU L e hn label))

include hAbove in
theorem unitary_beta_value :
    SourceUnitaryStaircaseIsotypicR3.beta F K hquad lengths p χ hχ
      (CenteredUnitaryScalarElementR5.lowerElement F K hquad lengths s₀ hp x hx p) =
      SourceUnitaryStaircaseIsotypicR3.beta F K hquad lengths p χ hχ 1 *
        unitaryWeight F L n (unitaryUnitsEquiv F L K hquad e x) label := by
  rw [SourceSingleStringCentralValueR6.Unitary.beta_central_ratio F K hquad lengths s₀ hp x hx p χ
    (unitaryCharacter F K hquad lengths n hsize h hb hJordan hGU L e hn label) hχ hAbove,
    unitaryCharacter_scalar]
  congr 1
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr
    (unitaryCharacter F K hquad lengths n hsize h hb hJordan hGU L e hn label).degree_pos.ne')

end Unitary
end Feit.SourceSingleStringFullGreenR6
