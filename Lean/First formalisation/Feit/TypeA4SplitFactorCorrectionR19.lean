import Feit.TypeA4SplitTensorCorrectionR14
import Feit.SourcePositiveHeckeSplitR2
import Feit.TypeA4LongestWordUnitR13
import Feit.SplitMatrixTensorR2

/-! The registered type-A basis and absolute-simple inputs construct one
rational splitting. In each literal factor the existing normalized unit
implements the same conjugation as the image of the original longest word.
The existing tensor correction therefore supplies a rational fourth-root-of-one
unit for every diagonal factor. No splitting or selected matrix is an input. -/
noncomputable section
open scoped TensorProduct Kronecker
namespace Feit.TypeA4SplitFactorCorrectionR19
open CoxeterHeckePresentationR2 HeckeCoxeterBasisInputR2 HeckeAbsoluteSimpleInputR2
open TypeA4SplitTensorCorrectionR14 TypeA4LongestWordUnitR13

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (n : ι → Type) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (r : ℚ)
  (eA : TypeA ℚ 5 (r ^ 2) ≃ₐ[ℚ] ∀ i, Matrix (n i) (n i) ℚ)

def factor (i : ι) : TypeA ℚ 5 (r ^ 2) →ₐ[ℚ] Matrix (n i) (n i) ℚ :=
  (Pi.evalAlgHom ℚ (fun j => Matrix (n j) (n j) ℚ) i).comp eA.toAlgHom

theorem factor_surjective (i : ι) : Function.Surjective (factor n r eA i) := by
  intro M
  refine ⟨eA.symm (Pi.single i M), ?_⟩
  change eA (eA.symm (Pi.single i M)) i = M
  rw [AlgEquiv.apply_symm_apply, Pi.single_eq_same]

variable (hBasis : TypeABasisInput.{0}) (hAbsolute : TypeAAbsoluteSimpleInput.{0,0})
  (hr : r ≠ 0) (i : ι) [Nonempty (n i)]

theorem unit_conjugation_factor (x : Matrix (n i) (n i) ℚ) :
    (unit hBasis hAbsolute r hr (factor n r eA i) (factor_surjective n r eA i)
      (AlgEquiv.refl : Matrix (n i) (n i) ℚ ≃ₐ[ℚ] Matrix (n i) (n i) ℚ)).val * x *
      ((unit hBasis hAbsolute r hr (factor n r eA i) (factor_surjective n r eA i)
        (AlgEquiv.refl : Matrix (n i) (n i) ℚ ≃ₐ[ℚ] Matrix (n i) (n i) ℚ))⁻¹).val =
    eA (deltaUnit (r ^ 2) (pow_ne_zero 2 hr)).val i * x *
      eA (deltaUnit (r ^ 2) (pow_ne_zero 2 hr)).inv i := by
  let U := unit hBasis hAbsolute r hr (factor n r eA i)
    (factor_surjective n r eA i) (AlgEquiv.refl : Matrix (n i) (n i) ℚ ≃ₐ[ℚ] Matrix (n i) (n i) ℚ)
  let V := Units.map (factor n r eA i).toMonoidHom
    (deltaUnit (r ^ 2) (pow_ne_zero 2 hr))
  let s := scalar hBasis hAbsolute r hr (factor n r eA i)
    (factor_surjective n r eA i) (AlgEquiv.refl : Matrix (n i) (n i) ℚ ≃ₐ[ℚ] Matrix (n i) (n i) ℚ)
  have hv : V.val = factor n r eA i (TypeA4LongestWordR13.delta (r ^ 2)) := by
    change factor n r eA i (deltaUnit (r ^ 2) (pow_ne_zero 2 hr)).val = _
    rw [deltaUnit_val]
  have hu : U.val = s⁻¹ • V.val := by
    rw [hv]
    exact unit_val hBasis hAbsolute r hr (factor n r eA i)
      (factor_surjective n r eA i) (AlgEquiv.refl : Matrix (n i) (n i) ℚ ≃ₐ[ℚ] Matrix (n i) (n i) ℚ)
  have hc : U.val * x = (V.val * x * V.inv) * U.val := by
    rw [hu]
    simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, V.inv_val, mul_one]
  change U.val * x * U.inv = V.val * x * V.inv
  rw [hc, mul_assoc, U.val_inv, mul_one]

/-- The splitting and all rational diagonal corrections use one chosen eA.
The two explicit published inputs are retained; no inhabitant is asserted. -/
theorem exists_split_tensor_corrections
    (hBasis : TypeABasisInput.{0}) (hAbsolute : TypeAAbsoluteSimpleInput.{0,0})
    (r : ℚ) (hr : r ≠ 0) :
    ∃ (m : ℕ) (d : Fin m → ℕ), (∀ i, NeZero (d i)) ∧
      ∃ eA : TypeA ℚ 5 (r ^ 2) ≃ₐ[ℚ]
          ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℚ,
        ∀ i, ∃ B : (Matrix (Fin (d i) × Fin (d i)) (Fin (d i) × Fin (d i)) ℚ)ˣ,
          B ^ 4 = 1 ∧
          ∀ x y : Matrix (Fin (d i)) (Fin (d i)) ℚ,
            B.val * (x ⊗ₖ y) * B.inv =
              y ⊗ₖ (eA (deltaUnit (r ^ 2) (pow_ne_zero 2 hr)).val i * x *
                eA (deltaUnit (r ^ 2) (pow_ne_zero 2 hr)).inv i) := by
  obtain ⟨m, d, hd, ⟨eA⟩⟩ := SourcePositiveHeckeSplitR2.typeA_split
    hBasis hAbsolute 5 (by decide) (r ^ 2) (sq_pos_of_ne_zero hr)
  refine ⟨m, d, hd, eA, ?_⟩
  intro i
  letI : NeZero (d i) := hd i
  let n : Fin m → Type := fun j => Fin (d j)
  let rho := factor n r eA i
  have hsurj : Function.Surjective rho := factor_surjective n r eA i
  let e : Matrix (n i) (n i) ℚ ≃ₐ[ℚ] Matrix (n i) (n i) ℚ := AlgEquiv.refl
  let et := SplitMatrixTensorR2.matrixTensor ℚ (n i) (n i)
  let U := correctionUnit hBasis hAbsolute r hr rho hsurj e
  let B := Units.map et.toAlgHom.toMonoidHom U
  refine ⟨B, ?_, ?_⟩
  · change Units.map et.toAlgHom.toMonoidHom U ^ 4 = 1
    rw [← map_pow, correctionUnit_pow_four, map_one]
  · intro x y
    change et U.val * et (x ⊗ₜ[ℚ] y) * et ((U⁻¹).val) = _
    rw [← map_mul, ← map_mul, correctionUnit_conjugate]
    rw [unit_conjugation_factor n r eA hBasis hAbsolute hr i x]
    rfl

end Feit.TypeA4SplitFactorCorrectionR19
