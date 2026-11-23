import Feit.CentralCocycleIntersection
import Feit.ProjectiveMatrixDualityR2
import Feit.CyclotomicMatchedPairs

/-!
# Actual matrix representations on the common cocycle cover

Auxiliary linearization for the final paragraph of `duality_return.tex`.
The finite central extension and its normal/lower embeddings are the existing
`CentralCocycleExtension` construction. Fixed projective matrices satisfying
the same positive factor law become genuine representations over any field.
No existence of those projective matrices is asserted here.
-/

noncomputable section
namespace Feit.MatrixCocycleCoverR2
open CentralCocycleExtension ProjectiveMatrixDuality

variable {A Z K : Type*} [Group A] [CommGroup Z] [Field K]
  (N : Subgroup A) [N.Normal]
  (α : NormalizedCentralCocycle (A ⧸ N) Z) (ι : Z →* Kˣ)

private theorem scalar_projective_mul {r : ℕ} (z w c : Z)
    (P Q R : (Matrix (Fin r) (Fin r) K)ˣ)
    (h : P * Q = scalar (ι c) * R) :
    scalar (ι (z * w * c)) * R =
      (scalar (ι z) * P) * (scalar (ι w) * Q) := by
  simp only [map_mul]
  rw [mul_assoc (scalar (ι z) * scalar (ι w)), ← h]
  calc
    _ = scalar (ι z) * (scalar (ι w) * P) * Q := by simp only [mul_assoc]
    _ = scalar (ι z) * (P * scalar (ι w)) * Q := by
      rw [(scalar_commute (ι w) P).eq]
    _ = _ := by simp only [mul_assoc]

section Upper
variable {r : ℕ} (P : A → (Matrix (Fin r) (Fin r) K)ˣ)
  (hP1 : P 1 = 1)
  (hPmul : ∀ a b, P a * P b = scalar
    (ι (α (QuotientGroup.mk' N a) (QuotientGroup.mk' N b))) * P (a * b))

def upperUnits : Extension N α →* (Matrix (Fin r) (Fin r) K)ˣ where
  toFun x := scalar (ι x.scalar) * P x.base
  map_one' := by simp only [one_scalar, one_base, hP1, map_one, one_mul]
  map_mul' x y := scalar_projective_mul ι x.scalar y.scalar
    (α (QuotientGroup.mk' N x.base) (QuotientGroup.mk' N y.base))
    (P x.base) (P y.base) (P (x.base * y.base)) (hPmul x.base y.base)

@[simp] theorem upperUnits_apply (x : Extension N α) :
    upperUnits N α ι P hP1 hPmul x = scalar (ι x.scalar) * P x.base := rfl

def upperRepresentation : Representation K (Extension N α) (Fin r → K) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp
    ((Units.coeHom _).comp (upperUnits N α ι P hP1 hPmul))

@[simp] theorem upperRepresentation_matrix (x : Extension N α) :
    LinearMap.toMatrix' (upperRepresentation N α ι P hP1 hPmul x) =
      (upperUnits N α ι P hP1 hPmul x : Matrix (Fin r) (Fin r) K) := by
  exact LinearMap.toMatrix'_toLin' _

theorem upperRepresentation_character (x : Extension N α) :
    (upperRepresentation N α ι P hP1 hPmul).character x =
      Matrix.trace (upperUnits N α ι P hP1 hPmul x : Matrix (Fin r) (Fin r) K) := by
  exact Matrix.trace_toLin'_eq _

@[simp] theorem upperUnits_normal (n : N) :
    upperUnits N α ι P hP1 hPmul (normalInclusion N α n) = P n := by
  simp only [upperUnits_apply, normalInclusion_scalar, normalInclusion_base,
    map_one, one_mul]

@[simp] theorem upperUnits_central (z : Z) :
    upperUnits N α ι P hP1 hPmul (centralInclusion N α z) = scalar (ι z) := by
  change scalar (ι z) * P 1 = _
  rw [hP1, mul_one]

end Upper

section Lower
variable (H : Subgroup A) {s : ℕ} (Q : H → (Matrix (Fin s) (Fin s) K)ˣ)
  (hQ1 : Q 1 = 1)
  (hQmul : ∀ a b : H, Q a * Q b = scalar
    (ι (α (QuotientGroup.mk' N a.val) (QuotientGroup.mk' N b.val))) * Q (a * b))

def lowerUnits : lower N α H →* (Matrix (Fin s) (Fin s) K)ˣ where
  toFun x := scalar (ι x.val.scalar) * Q (lowerProjection N α H x)
  map_one' := by
    change scalar (ι 1) * Q 1 = 1
    rw [map_one, map_one, hQ1, one_mul]
  map_mul' x y := by
    exact scalar_projective_mul ι x.val.scalar y.val.scalar
      (α (QuotientGroup.mk' N x.val.base) (QuotientGroup.mk' N y.val.base))
      (Q (lowerProjection N α H x)) (Q (lowerProjection N α H y))
      (Q (lowerProjection N α H x * lowerProjection N α H y))
      (hQmul (lowerProjection N α H x) (lowerProjection N α H y))

@[simp] theorem lowerUnits_apply (x : lower N α H) :
    lowerUnits N α ι H Q hQ1 hQmul x =
      scalar (ι x.val.scalar) * Q (lowerProjection N α H x) := rfl

def lowerRepresentation : Representation K (lower N α H) (Fin s → K) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp
    ((Units.coeHom _).comp (lowerUnits N α ι H Q hQ1 hQmul))

@[simp] theorem lowerRepresentation_matrix (x : lower N α H) :
    LinearMap.toMatrix' (lowerRepresentation N α ι H Q hQ1 hQmul x) =
      (lowerUnits N α ι H Q hQ1 hQmul x : Matrix (Fin s) (Fin s) K) := by
  exact LinearMap.toMatrix'_toLin' _

theorem lowerRepresentation_character (x : lower N α H) :
    (lowerRepresentation N α ι H Q hQ1 hQmul).character x =
      Matrix.trace (lowerUnits N α ι H Q hQ1 hQmul x : Matrix (Fin s) (Fin s) K) := by
  exact Matrix.trace_toLin'_eq _

@[simp] theorem lowerUnits_normal (m : N.subgroupOf H) :
    lowerUnits N α ι H Q hQ1 hQmul (lowerNormalInclusion N α H m) = Q m := by
  simp only [lowerUnits_apply, lowerNormalInclusion_val, normalInclusion_scalar,
    lowerProjection_normal, map_one, one_mul]

end Lower
end Feit.MatrixCocycleCoverR2
