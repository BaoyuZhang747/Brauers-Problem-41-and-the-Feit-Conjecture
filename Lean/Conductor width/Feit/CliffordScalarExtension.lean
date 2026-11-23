import Feit.CliffordHom
import Feit.ScalarExtensionHom

/-!
# Scalar extension of an actual projective Clifford extension

All operators are already given in finite coordinates over the smaller
field. Mapping their matrices and their inverse matrices constructs actual
linear equivalences over the larger field. The projective factor law and
normal restriction are transported from the given extension.
-/

noncomputable section

namespace Feit

variable {K L m : Type*} [Field K] [Field L] [Fintype m] [DecidableEq m]

/-- Entrywise field extension as a ring homomorphism on coordinate endomorphisms. -/
def coordinateEndScalarExtension (φ : K →+* L) :
    Module.End K (m → K) →+* Module.End L (m → L) where
  toFun A := Matrix.toLin' ((LinearMap.toMatrix' A).map φ)
  map_one' := by
    simp only [LinearMap.toMatrix'_one,
      Matrix.map_one φ (map_zero φ) (map_one φ), Matrix.toLin'_one]
    rfl
  map_mul' A B := by
    simp only [LinearMap.toMatrix'_mul, Matrix.map_mul, Matrix.toLin'_mul]
    rfl
  map_zero' := by simp
  map_add' A B := by
    rw [map_add]
    have hmap : (LinearMap.toMatrix' A + LinearMap.toMatrix' B).map φ =
        (LinearMap.toMatrix' A).map φ + (LinearMap.toMatrix' B).map φ := by
      ext i j
      simp
    rw [hmap, map_add]

@[simp]
theorem toMatrix_coordinateEndScalarExtension (φ : K →+* L)
    (A : Module.End K (m → K)) :
    LinearMap.toMatrix' (coordinateEndScalarExtension φ A) =
      (LinearMap.toMatrix' A).map φ := LinearMap.toMatrix'_toLin' _

/-- Scalar multiplication transports along the given field embedding. -/
theorem coordinateEndScalarExtension_smul (φ : K →+* L) (a : K)
    (A : Module.End K (m → K)) :
    coordinateEndScalarExtension φ (a • A) = φ a • coordinateEndScalarExtension φ A := by
  apply LinearMap.toMatrix'.injective
  simp only [toMatrix_coordinateEndScalarExtension, map_smul]
  ext i j
  simp [smul_eq_mul]

/-- Map a finite-coordinate linear equivalence and its inverse entrywise. -/
def coordinateEquivScalarExtension (φ : K →+* L) (e : (m → K) ≃ₗ[K] (m → K)) :
    (m → L) ≃ₗ[L] (m → L) where
  __ := coordinateEndScalarExtension φ e.toLinearMap
  invFun := coordinateEndScalarExtension φ e.symm.toLinearMap
  left_inv x := by
    change coordinateEndScalarExtension φ e.symm.toLinearMap
      (coordinateEndScalarExtension φ e.toLinearMap x) = x
    have he : e.symm.toLinearMap * e.toLinearMap = 1 := by ext y; simp
    have hh := congrArg (fun A => coordinateEndScalarExtension φ A x) he
    simpa only [map_mul, map_one, Module.End.mul_apply, Module.End.one_apply] using hh
  right_inv x := by
    change coordinateEndScalarExtension φ e.toLinearMap
      (coordinateEndScalarExtension φ e.symm.toLinearMap x) = x
    have he : e.toLinearMap * e.symm.toLinearMap = 1 := by ext y; simp
    have hh := congrArg (fun A => coordinateEndScalarExtension φ A x) he
    simpa only [map_mul, map_one, Module.End.mul_apply, Module.End.one_apply] using hh

@[simp]
theorem coordinateEquivScalarExtension_toLinearMap (φ : K →+* L)
    (e : (m → K) ≃ₗ[K] (m → K)) :
    (coordinateEquivScalarExtension φ e).toLinearMap =
      coordinateEndScalarExtension φ e.toLinearMap := rfl

@[simp]
theorem toMatrix_coordinateEquivScalarExtension (φ : K →+* L)
    (e : (m → K) ≃ₗ[K] (m → K)) :
    LinearMap.toMatrix' (coordinateEquivScalarExtension φ e).toLinearMap =
      (LinearMap.toMatrix' e.toLinearMap).map φ := toMatrix_coordinateEndScalarExtension φ _

/-- Mapped endomorphisms act on mapped vectors by mapping the original action. -/
theorem coordinateEndScalarExtension_apply_map (φ : K →+* L)
    (A : Module.End K (m → K)) (x : m → K) :
    coordinateEndScalarExtension φ A (fun i => φ (x i)) = fun i => φ (A x i) := by
  funext i
  change Matrix.mulVec ((LinearMap.toMatrix' A).map φ) (φ ∘ x) i = φ (A x i)
  rw [← RingHom.map_mulVec, LinearMap.toMatrix'_mulVec]

theorem coordinateEquivScalarExtension_apply_map (φ : K →+* L)
    (e : (m → K) ≃ₗ[K] (m → K)) (x : m → K) :
    coordinateEquivScalarExtension φ e (fun i => φ (x i)) = fun i => φ (e x i) :=
  coordinateEndScalarExtension_apply_map φ e.toLinearMap x

namespace CliffordHom.Extension

variable {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
  {ρ : Representation K N (m → K)} (P : CliffordHom.Extension N ρ)

/-- The actual Clifford extension after mapping all coefficients. -/
def extendScalars (φ : K →+* L) :
    CliffordHom.Extension N (coordinateScalarExtension φ ρ) where
  projective g := coordinateEquivScalarExtension φ (P.projective g)
  factor q r := Units.map φ.toMonoidHom (P.factor q r)
  normalized := by
    constructor
    · intro q
      change Units.map φ.toMonoidHom (P.factor 1 q) = 1
      rw [P.normalized.1, map_one]
    · intro q
      change Units.map φ.toMonoidHom (P.factor q 1) = 1
      rw [P.normalized.2, map_one]
  mul g h x := by
    have hm : (P.projective g).toLinearMap * (P.projective h).toLinearMap =
        (P.factor (QuotientGroup.mk' N g) (QuotientGroup.mk' N h) : K) •
          (P.projective (g * h)).toLinearMap := by
      apply LinearMap.ext
      intro y
      exact P.mul g h y
    have he := congrArg (coordinateEndScalarExtension φ) hm
    rw [map_mul, coordinateEndScalarExtension_smul] at he
    exact congrArg (fun A => A x) he
  normal n x := by
    have hn : (P.projective (n : G)).toLinearMap = ρ n := by
      apply LinearMap.ext
      intro y
      exact P.normal n y
    change coordinateEndScalarExtension φ (P.projective (n : G)).toLinearMap x =
      coordinateScalarExtension φ ρ n x
    rw [hn]
    rfl

@[simp]
theorem extendScalars_factor (φ : K →+* L) (q r : G ⧸ N) :
    (P.extendScalars φ).factor q r = Units.map φ.toMonoidHom (P.factor q r) := rfl

@[simp]
theorem extendScalars_projective_toMatrix (φ : K →+* L) (g : G) :
    LinearMap.toMatrix' ((P.extendScalars φ).projective g).toLinearMap =
      (LinearMap.toMatrix' (P.projective g).toLinearMap).map φ :=
  toMatrix_coordinateEquivScalarExtension φ _

/-- Explicit compatibility with the coordinate inclusion of the smaller space. -/
theorem extendScalars_projective_apply_map (φ : K →+* L) (g : G) (x : m → K) :
    (P.extendScalars φ).projective g (fun i => φ (x i)) =
      fun i => φ (P.projective g x i) :=
  coordinateEquivScalarExtension_apply_map φ (P.projective g) x

end CliffordHom.Extension
end Feit
