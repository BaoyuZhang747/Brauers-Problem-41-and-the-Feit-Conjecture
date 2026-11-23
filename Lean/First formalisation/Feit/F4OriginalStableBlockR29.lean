import Feit.F4OriginalFlagOperatorsR29
import Feit.StableHeckeScalarTransportR29
import Feit.F4QuadraticMatrixTransportR29

/-! The original stable flag block supplies the exact hypothesis of the
independently cited stable-Hecke input. Its same quadratic-field involution
then implements the actual complex flag operator on that block. -/
noncomputable section
open scoped Classical TensorProduct
namespace Feit.F4OriginalStableBlockR29
open EndomorphismFixedPeriodR11 F4OriginalPrincipalInterfacesR29
open F4OriginalFlagOperatorsR29 StandardMatrixProductCornerR2
open RationalMatrixBaseChangeR2 RationalHeckeCornerR2 MatrixComponentRangeR14

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))] (D : FlagGeometry sigma f hr)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (H : HeckeData sigma f hr D n)

def blockElement (i : ι) : Hecke f := H.decomposition.symm (Pi.single i 1)

theorem split_blockElement (i : ι) :
    splitBaseChange ℂ n H.decomposition (1 ⊗ₜ[ℚ] blockElement sigma f hr D n H i) =
      Pi.single i (1 : Matrix (n i) (n i) ℂ) := by
  funext j
  rw [splitBaseChange_tmul]
  simp only [blockElement, AlgEquiv.apply_symm_apply, one_smul]
  by_cases hj : j = i
  · subst j; simp
  · simp [hj, Ne.symm hj]

theorem split_rational_injective (a b : Hecke f)
    (h : splitBaseChange ℂ n H.decomposition (1 ⊗ₜ[ℚ] a) =
      splitBaseChange ℂ n H.decomposition (1 ⊗ₜ[ℚ] b)) : a = b := by
  apply H.decomposition.injective
  funext i
  ext r s
  have he := congrArg (fun z => z i r s) h
  change (1 : ℂ) * (H.decomposition a i r s : ℂ) =
    (1 : ℂ) * (H.decomposition b i r s : ℂ) at he
  rw [one_mul, one_mul] at he
  exact Rat.cast_injective he

theorem block_original (i : ι) :
    component n (complexFlag sigma f hr D)
      (matrixDecomposition n H.decomposition (complexFlag sigma f hr D) H.full) i 1 =
      H.full (1 ⊗ₜ[ℚ] blockElement sigma f hr D n H i) := by
  change H.full ((splitBaseChange ℂ n H.decomposition).symm (Pi.single i 1)) = _
  rw [← split_blockElement sigma f hr D n H i, AlgEquiv.symm_apply_apply]

theorem stable_factor_of_commutes (i : ι)
    (hcomm : Commute (gamma sigma f hr D).val
      (component n (complexFlag sigma f hr D)
        (matrixDecomposition n H.decomposition (complexFlag sigma f hr D) H.full) i 1).toLinearMap) :
    H.diagram (blockElement sigma f hr D n H i) = blockElement sigma f hr D n H i := by
  rw [block_original sigma f hr D n H i] at hcomm
  have h := complex_rational_intertwining sigma f hr D n H
    (blockElement sigma f hr D n H i)
  have he := congrArg (fun T : Module.End ℂ (ℂ ⊗[ℚ] (Flag sigma f hr D → ℚ)) =>
    T * (gamma sigma f hr D).inv) (hcomm.eq.symm.trans h)
  have hl : (H.full (1 ⊗ₜ[ℚ] blockElement sigma f hr D n H i)).toLinearMap =
      (H.full (1 ⊗ₜ[ℚ] H.diagram (blockElement sigma f hr D n H i))).toLinearMap := by
    simpa only [mul_assoc, Units.val_inv, mul_one] using he
  have hv : H.full (1 ⊗ₜ[ℚ] blockElement sigma f hr D n H i) =
      H.full (1 ⊗ₜ[ℚ] H.diagram (blockElement sigma f hr D n H i)) := by
    exact Representation.IntertwiningMap.ext hl
  exact (split_rational_injective sigma f hr D n H _ _
    (congrArg (splitBaseChange ℂ n H.decomposition) (H.full.injective hv))).symm

theorem exists_original_involution (hStable : StableInvolutionInput sigma f hr D n H)
    (i : ι)
    (hcomm : Commute (gamma sigma f hr D).val
      (component n (complexFlag sigma f hr D)
        (matrixDecomposition n H.decomposition (complexFlag sigma f hr D) H.full) i 1).toLinearMap) :
    ∃ J : (Matrix (n i) (n i) quadraticField)ˣ,
      J ^ 2 = 1 ∧
      (F4QuadraticMatrixTransportR29.complexUnit J) ^ 2 = 1 ∧
      ∀ M : Matrix (n i) (n i) ℂ,
        (gamma sigma f hr D).val *
          (component n (complexFlag sigma f hr D)
            (matrixDecomposition n H.decomposition (complexFlag sigma f hr D) H.full) i M).toLinearMap *
          (gamma sigma f hr D).inv =
          (component n (complexFlag sigma f hr D)
            (matrixDecomposition n H.decomposition (complexFlag sigma f hr D) H.full) i
              ((F4QuadraticMatrixTransportR29.complexUnit J).val * M *
                (F4QuadraticMatrixTransportR29.complexUnit J).inv)).toLinearMap := by
  obtain ⟨J, hJ, hinner⟩ := hStable i
    (stable_factor_of_commutes sigma f hr D n H i hcomm)
  refine ⟨J, hJ, F4QuadraticMatrixTransportR29.complexUnit_square J hJ, ?_⟩
  intro M
  have hs := StableHeckeScalarTransportR29.inner_all_matrices n quadraticField.val
    H.decomposition H.diagram i J hinner M
  have ht : tensorDiagram sigma f hr D n H
      ((splitBaseChange ℂ n H.decomposition).symm (Pi.single i M)) =
      (splitBaseChange ℂ n H.decomposition).symm
        (Pi.single i ((F4QuadraticMatrixTransportR29.complexUnit J).val * M *
          (F4QuadraticMatrixTransportR29.complexUnit J).inv)) := by
    apply (splitBaseChange ℂ n H.decomposition).injective
    rw [AlgEquiv.apply_symm_apply]
    exact hs
  have he := full_intertwining sigma f hr D n H
    ((splitBaseChange ℂ n H.decomposition).symm (Pi.single i M))
  rw [ht] at he
  have hmul := congrArg
    (fun T : Module.End ℂ (ℂ ⊗[ℚ] (Flag sigma f hr D → ℚ)) =>
      T * (gamma sigma f hr D).inv) he
  simpa only [component, matrixDecomposition, AlgEquiv.trans_apply,
    mul_assoc, Units.val_inv, mul_one] using hmul

end Feit.F4OriginalStableBlockR29
