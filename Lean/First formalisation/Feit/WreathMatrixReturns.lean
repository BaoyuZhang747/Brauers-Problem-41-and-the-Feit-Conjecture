import Feit.WreathTensorCoordinates
import Feit.WreathTensorReturns
import Feit.WreathCentralizer
import Feit.WreathFunctor
import Feit.ProjectiveIntertwiners
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Derived coefficient-return matrices on the actual wreath group

A base matrix return supplies a genuine linear equivalence. Its tensor power
intertwines the full wreath action by the previously proved uniform-scalar
theorem. Taking its actual tensor-basis matrix gives a unit and the literal
coefficient-return equation, with the product of the original scalar character.
-/

noncomputable section
open scoped TensorProduct BigOperators
open Module

namespace Feit.WreathTensor

variable {K H A I κ : Type*} [Field K] [Group H] [Group A]
  [Fintype I] [DecidableEq I] [Fintype κ] [DecidableEq κ]

/-- The actual linear equivalence determined by the base matrix unit. -/
def baseReturnEquiv (T : (Matrix κ κ K)ˣ) : (κ → K) ≃ₗ[K] (κ → K) :=
  (Matrix.GeneralLinearGroup.toLin T).toLinearEquiv

@[simp] theorem baseReturnEquiv_apply (T : (Matrix κ κ K)ˣ) (v : κ → K) :
    baseReturnEquiv T v = Matrix.toLin' (T : Matrix κ κ K) v := rfl

/-- The concrete tensor-basis matrix of the tensor of the base equivalence. -/
def tensorReturnMatrix (T : (Matrix κ κ K)ˣ) : (Matrix (I → κ) (I → κ) K)ˣ :=
  Units.map (LinearMap.toMatrixAlgEquiv coordinateBasis).toMonoidHom
    (LinearMap.GeneralLinearGroup.ofLinearEquiv
      (PiTensorProduct.congr (fun _ : I => baseReturnEquiv T)))

@[simp] theorem tensorReturnMatrix_val (T : (Matrix κ κ K)ˣ) :
    (tensorReturnMatrix (I := I) T : Matrix (I → κ) (I → κ) K) =
      LinearMap.toMatrixAlgEquiv coordinateBasis
        (PiTensorProduct.congr (fun _ : I => baseReturnEquiv T)).toLinearMap := rfl

/-- The raw base matrix equation gives the actual scalar-intertwining equation. -/
theorem baseReturnEquiv_intertwines (R : Representation K H (κ → K))
    (σ : K ≃+* K) (χ : H →* Kˣ) (T : (Matrix κ κ K)ˣ)
    (hT : ∀ h, (T : Matrix κ κ K) * (LinearMap.toMatrix' (R h)).map σ =
      (χ h : K) • LinearMap.toMatrix' (R h) * (T : Matrix κ κ K))
    (h : H) (v : κ → K) :
    baseReturnEquiv T (coordinateScalarExtension σ.toRingHom R h v) =
      (χ h : K) • R h (baseReturnEquiv T v) := by
  have hl := congrArg (Matrix.toLinAlgEquiv' : Matrix κ κ K ≃ₐ[K] Module.End K (κ → K)) (hT h)
  simp only [map_mul, map_smul] at hl
  change Matrix.toLin' (T : Matrix κ κ K) *
      Matrix.toLin' ((LinearMap.toMatrix' (R h)).map σ) =
    (χ h : K) • Matrix.toLin' (LinearMap.toMatrix' (R h)) *
      Matrix.toLin' (T : Matrix κ κ K) at hl
  rw [Matrix.toLin'_toMatrix'] at hl
  change Matrix.toLin' (T : Matrix κ κ K)
      (Matrix.toLin' ((LinearMap.toMatrix' (R h)).map σ) v) = _
  simpa only [Module.End.mul_apply, LinearMap.smul_apply, Matrix.toLin'_toMatrix',
    baseReturnEquiv_apply] using
    LinearMap.congr_fun hl v

variable (a : A →* Equiv.Perm I)

/-- The wreath return is derived from the base return using the actual tensor
equivalence; no wreath-level matrix equation is supplied as an assumption. -/
theorem tensorReturnMatrix_return (R : Representation K H (κ → K))
    (σ : K ≃+* K) (χ : H →* Kˣ) (T : (Matrix κ κ K)ˣ)
    (hT : ∀ h, (T : Matrix κ κ K) * (LinearMap.toMatrix' (R h)).map σ =
      (χ h : K) • LinearMap.toMatrix' (R h) * (T : Matrix κ κ K))
    (x : PermutationWreathProduct H a) :
    (tensorReturnMatrix (I := I) T : Matrix (I → κ) (I → κ) K) *
        (matrixRepresentation a R x).map σ =
      (scalarCharacter a χ x : K) • matrixRepresentation a R x *
        (tensorReturnMatrix (I := I) T : Matrix (I → κ) (I → κ) K) := by
  have ht := (uniformScalarEquiv a χ (coordinateScalarExtension σ.toRingHom R) R
    (baseReturnEquiv T) (baseReturnEquiv_intertwines R σ χ T hT)).isIntertwining' x
  change (PiTensorProduct.congr (fun _ : I => baseReturnEquiv T)).toLinearMap *
      representation a (coordinateScalarExtension σ.toRingHom R) x =
    (scalarCharacter a χ x : K) • representation a R x *
      (PiTensorProduct.congr (fun _ : I => baseReturnEquiv T)).toLinearMap at ht
  have hm := congrArg (LinearMap.toMatrixAlgEquiv
    (coordinateBasis (K := K) (I := I) (κ := κ))) ht
  simp only [map_mul, map_smul] at hm
  have hmap : (matrixRepresentation a R x).map σ =
      matrixRepresentation a (coordinateScalarExtension σ.toRingHom R) x :=
    matrixRepresentation_map a R σ.toRingHom x
  rw [hmap]
  exact hm

/-- The derived equation is exactly the existing coefficient-return interface. -/
theorem tensorReturnMatrix_hasCoefficientReturn (R : Representation K H (κ → K))
    (σ : K ≃+* K) (χ : H →* Kˣ) (T : (Matrix κ κ K)ˣ)
    (hT : ∀ h, (T : Matrix κ κ K) * (LinearMap.toMatrix' (R h)).map σ =
      (χ h : K) • LinearMap.toMatrix' (R h) * (T : Matrix κ κ K)) :
    ProjectiveIntertwiners.HasCoefficientReturn σ (scalarCharacter a χ)
      (matrixUnits a R) (tensorReturnMatrix (I := I) T) :=
  tensorReturnMatrix_return a R σ χ T hT

/-- Both tensor systems return with the same product scalar character even
when their component dimensions differ. -/
theorem tensorReturnMatrix_common {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Representation K H (κ → K)) (S : Representation K H (ι → K))
    (σ : K ≃+* K) (χ : H →* Kˣ)
    (T : (Matrix κ κ K)ˣ) (U : (Matrix ι ι K)ˣ)
    (hT : ∀ h, (T : Matrix κ κ K) * (LinearMap.toMatrix' (R h)).map σ =
      (χ h : K) • LinearMap.toMatrix' (R h) * (T : Matrix κ κ K))
    (hU : ∀ h, (U : Matrix ι ι K) * (LinearMap.toMatrix' (S h)).map σ =
      (χ h : K) • LinearMap.toMatrix' (S h) * (U : Matrix ι ι K)) :
    ProjectiveIntertwiners.HasCoefficientReturn σ (scalarCharacter a χ)
      (matrixUnits a R) (tensorReturnMatrix (I := I) T) ∧
    ProjectiveIntertwiners.HasCoefficientReturn σ (scalarCharacter a χ)
      (matrixUnits a S) (tensorReturnMatrix (I := I) U) :=
  ⟨tensorReturnMatrix_hasCoefficientReturn a R σ χ T hT,
    tensorReturnMatrix_hasCoefficientReturn a S σ χ U hU⟩

omit [DecidableEq I] in
/-- The product scalar character commutes with the actual map of wreath groups. -/
@[simp] theorem scalarCharacter_comp_mapCoefficients {L : Type*} [Group L]
    (f : L →* H) (χ : H →* Kˣ) :
    (scalarCharacter a χ).comp (PermutationWreathProduct.mapCoefficients a f) =
      scalarCharacter a (χ.comp f) := rfl

/-- Upper and lower tensor systems share one scalar character through the
actual wreath inclusion induced by a subgroup homomorphism. In particular,
take `f = B.subtype` for the lower component group in a matched pair. -/
theorem tensorReturnMatrix_common_pullback {L ι : Type*} [Group L]
    [Fintype ι] [DecidableEq ι] (f : L →* H)
    (R : Representation K H (κ → K)) (S : Representation K L (ι → K))
    (σ : K ≃+* K) (χ : H →* Kˣ)
    (T : (Matrix κ κ K)ˣ) (U : (Matrix ι ι K)ˣ)
    (hT : ∀ h, (T : Matrix κ κ K) * (LinearMap.toMatrix' (R h)).map σ =
      (χ h : K) • LinearMap.toMatrix' (R h) * (T : Matrix κ κ K))
    (hU : ∀ h, (U : Matrix ι ι K) * (LinearMap.toMatrix' (S h)).map σ =
      (χ (f h) : K) • LinearMap.toMatrix' (S h) * (U : Matrix ι ι K)) :
    ProjectiveIntertwiners.HasCoefficientReturn σ (scalarCharacter a χ)
      (matrixUnits a R) (tensorReturnMatrix (I := I) T) ∧
    ProjectiveIntertwiners.HasCoefficientReturn σ
      ((scalarCharacter a χ).comp (PermutationWreathProduct.mapCoefficients a f))
      (matrixUnits a S) (tensorReturnMatrix (I := I) U) := by
  rw [scalarCharacter_comp_mapCoefficients]
  exact ⟨tensorReturnMatrix_hasCoefficientReturn a R σ χ T hT,
    tensorReturnMatrix_hasCoefficientReturn a S σ (χ.comp f) U hU⟩

omit [DecidableEq I] in
/-- The product return character is trivial on the actual normal power. -/
theorem baseSubgroup_le_scalarCharacter_kernel (N : Subgroup H) (χ : H →* Kˣ)
    (hχ : N ≤ χ.ker) :
    PermutationWreathProduct.baseSubgroup (rho := a) N ≤ (scalarCharacter a χ).ker := by
  intro x hx
  have hn := (PermutationWreathProduct.mem_baseSubgroup_iff N x).mp hx
  change (∏ i, χ (x.left i)) = 1
  apply Finset.prod_eq_one
  intro i _
  exact hχ (hn.2 i)

omit [DecidableEq I] in
/-- Every actual subgroup contained in that normal power is also killed. -/
theorem scalarCharacter_kills_subgroup (N : Subgroup H) (χ : H →* Kˣ)
    (hχ : N ≤ χ.ker) (W : Subgroup (PermutationWreathProduct H a))
    (hW : W ≤ PermutationWreathProduct.baseSubgroup N) :
    W ≤ (scalarCharacter a χ).ker :=
  hW.trans (baseSubgroup_le_scalarCharacter_kernel a N χ hχ)

/-- The same product scalar character descends through the actual normal
quotient kernel; its values on representatives are unchanged. -/
def quotientScalarCharacter (N : Subgroup H) (χ : H →* Kˣ)
    (hχ : N ≤ χ.ker) (W : Subgroup (PermutationWreathProduct H a)) [W.Normal]
    (hW : W ≤ PermutationWreathProduct.baseSubgroup N) :
    (PermutationWreathProduct H a) ⧸ W →* Kˣ :=
  QuotientGroup.lift W (scalarCharacter a χ) (scalarCharacter_kills_subgroup a N χ hχ W hW)

omit [DecidableEq I] in
@[simp] theorem quotientScalarCharacter_mk (N : Subgroup H) (χ : H →* Kˣ)
    (hχ : N ≤ χ.ker) (W : Subgroup (PermutationWreathProduct H a)) [W.Normal]
    (hW : W ≤ PermutationWreathProduct.baseSubgroup N) (x : PermutationWreathProduct H a) :
    quotientScalarCharacter a N χ hχ W hW (QuotientGroup.mk' W x) = scalarCharacter a χ x := rfl

end Feit.WreathTensor
