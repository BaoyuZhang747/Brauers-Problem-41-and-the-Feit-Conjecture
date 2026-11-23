import Feit.RepresentationHomBaseChangeR2
import Feit.ScalarExtensionEvaluation

/-! The computational Hom equivalence for the literal tensor representations.
The pure-tensor formula proves its natural value without a naturality premise. -/

noncomputable section

open scoped TensorProduct
open Representation
open Feit.RepresentationHomBaseChangeR2

namespace Feit.RepresentationHomNaturalBaseChangeR18

section Coordinates

variable {k G V : Type*} [Field k] [Monoid G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (K : Type*) [Field K] [Algebra k K]

theorem baseChangeCoordinateEquiv_tmul (ρ : Representation k G V) (a : K) (v : V) :
    baseChangeCoordinateEquiv K ρ (a ⊗ₜ[k] v) =
      fun i => a * algebraMap k K (coordinateEquiv ρ v i) := by
  ext i
  simp [baseChangeCoordinateEquiv, Representation.Equiv.trans_apply,
    Algebra.smul_def, mul_comm]

end Coordinates

section Hom

variable {k G V W : Type*} [Field k] [Monoid G] [Finite G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  (K : Type*) [Field K] [Algebra k K]

/-- Conjugate the computational coordinate equivalence back to the given
representations. Both coordinate changes come from their actual finite bases. -/
def homBaseChangeEquiv (ρ : Representation k G V) (σ : Representation k G W) :
    K ⊗[k] IntertwiningMap ρ σ ≃ₗ[K]
      IntertwiningMap (IntegralReduction.baseChange (k := K) ρ)
        (IntegralReduction.baseChange (k := K) σ) := by
  letI : Fintype G := Fintype.ofFinite G
  exact ((homCongr (coordinateEquiv ρ) (coordinateEquiv σ)).baseChange k K _ _).trans
    ((explicitHomScalarExtensionEquiv (L := K) (coordinates ρ) (coordinates σ)).trans
      (homCongr (baseChangeCoordinateEquiv K ρ) (baseChangeCoordinateEquiv K σ)).symm)

/-- This is the canonical scalar-extension value on every pair of pure tensors. -/
theorem homBaseChangeEquiv_tmul_apply
    (ρ : Representation k G V) (σ : Representation k G W)
    (a b : K) (T : IntertwiningMap ρ σ) (v : V) :
    homBaseChangeEquiv K ρ σ (a ⊗ₜ[k] T) (b ⊗ₜ[k] v) =
      (a * b) ⊗ₜ[k] T v := by
  letI : Fintype G := Fintype.ofFinite G
  let Tc := homCongr (coordinateEquiv ρ) (coordinateEquiv σ) T
  let H := explicitHomScalarExtensionEquiv (L := K)
    (coordinates ρ) (coordinates σ) (a ⊗ₜ[k] Tc)
  change (baseChangeCoordinateEquiv K σ).symm
    (H (baseChangeCoordinateEquiv K ρ (b ⊗ₜ[k] v))) = _
  apply (baseChangeCoordinateEquiv K σ).injective
  change (baseChangeCoordinateEquiv K σ)
    ((baseChangeCoordinateEquiv K σ).symm
      (H (baseChangeCoordinateEquiv K ρ (b ⊗ₜ[k] v)))) =
    (baseChangeCoordinateEquiv K σ) ((a * b) ⊗ₜ[k] T v)
  rw [Representation.Equiv.apply_symm_apply,
    baseChangeCoordinateEquiv_tmul, baseChangeCoordinateEquiv_tmul]
  change H (b • (fun i => algebraMap k K (coordinateEquiv ρ v i))) =
    fun i => (a * b) * algebraMap k K (coordinateEquiv σ (T v) i)
  rw [map_smul]
  change b • (explicitHomScalarExtensionEquiv (L := K)
    (coordinates ρ) (coordinates σ) (a ⊗ₜ[k] Tc)
      (fun i => algebraMap k K (coordinateEquiv ρ v i))) = _
  rw [explicitHomScalarExtensionEquiv_tmul_apply]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul]
  change b * (a * algebraMap k K
    (coordinateEquiv σ (T ((coordinateEquiv ρ).symm (coordinateEquiv ρ v))) i)) = _
  rw [Representation.Equiv.symm_apply_apply]
  ring

/-- The underlying linear map is the genuine Hom scalar-extension map. -/
def homBaseChange (ρ : Representation k G V) (σ : Representation k G W) :
    K ⊗[k] IntertwiningMap ρ σ →ₗ[K]
      IntertwiningMap (IntegralReduction.baseChange (k := K) ρ)
        (IntegralReduction.baseChange (k := K) σ) :=
  (homBaseChangeEquiv K ρ σ).toLinearMap

theorem homBaseChange_tmul_apply
    (ρ : Representation k G V) (σ : Representation k G W)
    (a b : K) (T : IntertwiningMap ρ σ) (v : V) :
    homBaseChange K ρ σ (a ⊗ₜ[k] T) (b ⊗ₜ[k] v) =
      (a * b) ⊗ₜ[k] T v :=
  homBaseChangeEquiv_tmul_apply K ρ σ a b T v

theorem homBaseChange_bijective
    (ρ : Representation k G V) (σ : Representation k G W) :
    Function.Bijective (homBaseChange K ρ σ) :=
  (homBaseChangeEquiv K ρ σ).bijective

end Hom
end Feit.RepresentationHomNaturalBaseChangeR18
