import Feit.OddDOriginalRepeatedNaturalAttachmentR67
import Feit.CenteredJordanStringsR2

/-! The first repeated-pair centralizer application. The multiplicity section
is the SAME actual tensor section of the natural X centralizer. We derive its
commutation with centered gamma and construct the one-plane special-orthogonal
family from a literal Gram basis. No Spin lift, connected component, rational
orbit or character conclusion is an input or claimed here. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators Kronecker
namespace Feit.OddDOriginalRepeatedPairTensorR67
open OddDOriginalRepeatedTaylorProjectorR67 OddDOriginalRepeatedComponentModelR67
open OddDOriginalRepeatedNaturalAttachmentR67

section Tensor
variable {s t : ℕ} {K : Type*} [Field K]
variable (lengths : SignIndex s t → ℕ)

/-- The literal centered weights, independent of the multiplicity coordinate. -/
def centeredGamma (z : Kˣ) : Matrix (TensorIndex lengths) (TensorIndex lengths) K :=
  Matrix.diagonal fun a => (z : K) ^ CenteredJordanStringsR2.weight (lengths a.1) a.2.1

variable (J X : Matrix (TensorIndex lengths) (TensorIndex lengths) K)
variable (B : ∀ i : SignIndex s t, Matrix (Fin (multiplicity i)) (Fin (multiplicity i)) K)
variable (reduce : orthogonalCentralizer J X →* (∀ i, Factor B i))
variable (embed : (∀ i, Factor B i) →* orthogonalCentralizer J X)
variable (L : PublishedNaturalTensorInput lengths J X B reduce embed)

include L in
theorem tensor_section_commutes_centered (r : ∀ i, Factor B i) (z : Kˣ) :
    (embed r).val.val * centeredGamma lengths z =
      centeredGamma lengths z * (embed r).val.val := by
  rw [L.tensor_matrix]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [centeredGamma, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : i = j
  · subst j
    rcases a with ⟨a1, a2⟩
    rcases b with ⟨b1, b2⟩
    by_cases hab : a1 = b1
    · subst b1
      simp [Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply,
        Matrix.one_apply, mul_comm]
    · simp [Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply,
        Matrix.one_apply, hab]
  · simp [Matrix.blockDiagonal'_apply_ne, hij]

/-- The literal natural centralizer of BOTH X and its centered cocharacter. -/
def pairCentralizer : Subgroup (orthogonalCentralizer J X) where
  carrier := {g | ∀ z : Kˣ, g.val.val * centeredGamma lengths z =
    centeredGamma lengths z * g.val.val}
  one_mem' := by intro z; simp
  mul_mem' := by
    intro g h hg hh z
    change (g.val.val * h.val.val) * _ = _ * (g.val.val * h.val.val)
    calc
      _ = g.val.val * (h.val.val * centeredGamma lengths z) := mul_assoc _ _ _
      _ = g.val.val * (centeredGamma lengths z * h.val.val) := by rw [hh z]
      _ = (g.val.val * centeredGamma lengths z) * h.val.val := (mul_assoc _ _ _).symm
      _ = (centeredGamma lengths z * g.val.val) * h.val.val := by rw [hg z]
      _ = _ := mul_assoc _ _ _
  inv_mem' := by
    intro g hg z
    change (g.val⁻¹).val * _ = _ * (g.val⁻¹).val
    calc
      _ = (g.val⁻¹).val * (centeredGamma lengths z * g.val.val) * (g.val⁻¹).val := by
        simp [mul_assoc]
      _ = (g.val⁻¹).val * (g.val.val * centeredGamma lengths z) * (g.val⁻¹).val := by
        rw [hg z]
      _ = _ := by simp [← mul_assoc]

def pairSO : Subgroup (orthogonalCentralizer J X) :=
  naturalSO J X ⊓ pairCentralizer lengths J X

include L in
theorem tensor_section_mem_pair (r : ∀ i, Factor B i) :
    embed r ∈ pairCentralizer lengths J X :=
  tensor_section_commutes_centered lengths J X B reduce embed L r

end Tensor

section Plane
variable {K : Type*} [Field K]

def hyperbolicPlane : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, 0]

def planeDiagonal (z : Kˣ) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.diagonal ![(z : K), ((z⁻¹ : Kˣ) : K)]

def planeRotation (z : Kˣ) : (Matrix (Fin 2) (Fin 2) K)ˣ where
  val := planeDiagonal z
  inv := planeDiagonal z⁻¹
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [planeDiagonal, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [planeDiagonal, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]

def planeRotationHom : Kˣ →* (Matrix (Fin 2) (Fin 2) K)ˣ where
  toFun := planeRotation
  map_one' := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [planeRotation, planeDiagonal, Matrix.diagonal]
  map_mul' z w := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [planeRotation, planeDiagonal, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.diagonal, mul_comm, mul_left_comm, mul_assoc]

theorem plane_rotation_gram (z : Kˣ) :
    (planeRotation z).val.transpose * hyperbolicPlane * (planeRotation z).val =
      (hyperbolicPlane : Matrix (Fin 2) (Fin 2) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeRotation, planeDiagonal, hyperbolicPlane, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.transpose_apply, Matrix.diagonal]

theorem plane_rotation_det (z : Kˣ) : (planeRotation z).val.det = 1 := by
  simp [planeRotation, planeDiagonal, Matrix.det_fin_two, Matrix.diagonal]

variable (B2 : Matrix (Fin 2) (Fin 2) K) (C : (Matrix (Fin 2) (Fin 2) K)ˣ)
variable (hC : C.val.transpose * B2 * C.val = hyperbolicPlane)

def planeFactor (z : Kˣ) : orthogonalCentralizer B2 0 :=
  ⟨C * planeRotation z * C⁻¹, by
    constructor
    · change (C.val * (planeRotation z).val * (C⁻¹).val).transpose * B2 *
        (C.val * (planeRotation z).val * (C⁻¹).val) = B2
      calc
        _ = (C⁻¹).val.transpose *
            ((planeRotation z).val.transpose * (C.val.transpose * B2 * C.val) *
              (planeRotation z).val) * (C⁻¹).val := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (C⁻¹).val.transpose * hyperbolicPlane * (C⁻¹).val := by
          rw [hC, plane_rotation_gram]
        _ = B2 := by
          rw [← hC]
          have he : C.val * (C⁻¹).val = 1 := by simp
          calc
            _ = (C.val * (C⁻¹).val).transpose * B2 * (C.val * (C⁻¹).val) := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
            _ = B2 := by rw [he]; simp
    · simp⟩

def planeFactorHom : Kˣ →* orthogonalCentralizer B2 0 where
  toFun := planeFactor B2 C hC
  map_one' := by
    apply Subtype.ext
    change C * planeRotationHom (1 : Kˣ) * C⁻¹ = 1
    rw [map_one]; simp
  map_mul' z w := by
    apply Subtype.ext
    change C * planeRotationHom (z * w) * C⁻¹ =
      (C * planeRotationHom z * C⁻¹) * (C * planeRotationHom w * C⁻¹)
    rw [map_mul]
    simp [mul_assoc]

theorem plane_factor_matrix (z : Kˣ) :
    (planeFactor B2 C hC z).val.val = C.val * planeDiagonal z * (C⁻¹).val := rfl

theorem plane_factor_det (z : Kˣ) : (planeFactor B2 C hC z).val.val.det = 1 := by
  change Matrix.det (C.val * (planeRotation z).val * (C⁻¹).val) = 1
  rw [Matrix.det_units_conj]
  exact plane_rotation_det z
end Plane

section OnePlane
variable {s t : ℕ} {K : Type*} [Field K]
variable (lengths : SignIndex s t → ℕ)
variable (J X : Matrix (TensorIndex lengths) (TensorIndex lengths) K)
variable (B : ∀ i : SignIndex s t, Matrix (Fin (multiplicity i)) (Fin (multiplicity i)) K)
variable (reduce : orthogonalCentralizer J X →* (∀ i, Factor B i))
variable (embed : (∀ i, Factor B i) →* orthogonalCentralizer J X)
variable (L : PublishedNaturalTensorInput lengths J X B reduce embed)
variable (a : Fin (t - s)) (C : (Matrix (Fin 2) (Fin 2) K)ˣ)
variable (hC : Mul.mul (α := Matrix (Fin 2) (Fin 2) K) C.val.transpose (B (Sum.inr a)) * C.val = hyperbolicPlane)

def onePlaneFactors (z : Kˣ) : ∀ i, Factor B i :=
  Function.update (fun i => (1 : Factor B i)) (Sum.inr a)
    (planeFactor (B (Sum.inr a)) C hC z)

theorem one_plane_factor_det (z : Kˣ) (i : SignIndex s t) :
    ((onePlaneFactors B a C hC z i).val.val).det = 1 := by
  by_cases hi : i = Sum.inr a
  · subst i
    have he : onePlaneFactors B a C hC z (Sum.inr a) =
        planeFactor (B (Sum.inr a)) C hC z :=
      Function.update_self (α := SignIndex s t) (β := fun i => ↥(Factor B i)) (Sum.inr a) (planeFactor (B (Sum.inr a)) C hC z)
        (fun i => (1 : Factor B i))
    exact (congrArg (fun r : Factor B (Sum.inr a) => r.val.val.det) he).trans
      (plane_factor_det (B (Sum.inr a)) C hC z)
  · simp [onePlaneFactors, Function.update, hi]

def onePlaneFactorsHom : Kˣ →* (∀ i, Factor B i) where
  toFun := onePlaneFactors B a C hC
  map_one' := by
    funext i
    by_cases hi : i = Sum.inr a
    · subst i
      change onePlaneFactors B a C hC (1 : Kˣ) (Sum.inr a) = 1
      have he : onePlaneFactors B a C hC (1 : Kˣ) (Sum.inr a) =
          planeFactor (B (Sum.inr a)) C hC 1 :=
        Function.update_self (α := SignIndex s t) (β := fun i => ↥(Factor B i)) (Sum.inr a) (planeFactor (B (Sum.inr a)) C hC 1)
          (fun i => (1 : Factor B i))
      exact he.trans (planeFactorHom (B (Sum.inr a)) C hC).map_one
    · simp [onePlaneFactors, Function.update, hi]
  map_mul' z w := by
    funext i
    by_cases hi : i = Sum.inr a
    · subst i
      change onePlaneFactors B a C hC (z * w) (Sum.inr a) =
        onePlaneFactors B a C hC z (Sum.inr a) * onePlaneFactors B a C hC w (Sum.inr a)
      have he (u : Kˣ) : onePlaneFactors B a C hC u (Sum.inr a) =
          planeFactor (B (Sum.inr a)) C hC u :=
        Function.update_self (α := SignIndex s t) (β := fun i => ↥(Factor B i)) (Sum.inr a) (planeFactor (B (Sum.inr a)) C hC u)
          (fun i => (1 : Factor B i))
      have hr : planeFactor (B (Sum.inr a)) C hC z * planeFactor (B (Sum.inr a)) C hC w =
          onePlaneFactors B a C hC z (Sum.inr a) * onePlaneFactors B a C hC w (Sum.inr a) :=
        (congrArg (fun v : Factor B (Sum.inr a) => Mul.mul (α := ↥(Factor B (Sum.inr a))) v (planeFactor (B (Sum.inr a)) C hC w))
          (he z).symm).trans
          (congrArg (fun v : Factor B (Sum.inr a) => Mul.mul (α := ↥(Factor B (Sum.inr a))) (onePlaneFactors B a C hC z (Sum.inr a)) v)
            (he w).symm)
      exact (he (z * w)).trans (((planeFactorHom (B (Sum.inr a)) C hC).map_mul z w).trans hr)
    · simp [onePlaneFactors, Function.update, hi]

include L in
theorem one_plane_embed_det (z : Kˣ) :
    (embed (onePlaneFactors B a C hC z)).val.val.det = 1 := by
  rw [natural_determinant_tensor lengths J X B reduce embed L]
  rw [L.section_eq]
  unfold tensorProductDeterminant
  apply Finset.prod_eq_one
  intro i hi
  rw [Matrix.det_kronecker]
  simp [factorMatrix, one_plane_factor_det B a C hC z i]

def onePlanePairHom : Kˣ →* pairSO lengths J X where
  toFun z := ⟨embed (onePlaneFactors B a C hC z),
    ⟨one_plane_embed_det lengths J X B reduce embed L a C hC z,
      tensor_section_mem_pair lengths J X B reduce embed L _⟩⟩
  map_one' := by
    apply Subtype.ext
    change embed (onePlaneFactorsHom B a C hC 1) = 1
    rw [map_one, map_one]
  map_mul' z w := by
    apply Subtype.ext
    change embed (onePlaneFactorsHom B a C hC (z*w)) =
      embed (onePlaneFactorsHom B a C hC z) * embed (onePlaneFactorsHom B a C hC w)
    rw [map_mul, map_mul]

theorem original_one_plane_pair_matrix (z : Kˣ) :
    (onePlanePairHom lengths J X B reduce embed L a C hC z).val.val.val =
      Matrix.blockDiagonal' (fun i =>
        (1 : Matrix (Fin (lengths i)) (Fin (lengths i)) K) ⊗ₖ
          (onePlaneFactors B a C hC z i).val.val) :=
  L.tensor_matrix _

theorem original_one_plane_selected_matrix (z : Kˣ) :
    (onePlaneFactors B a C hC z (Sum.inr a)).val.val =
      C.val * planeDiagonal z * (C⁻¹).val := by
  have he : onePlaneFactors B a C hC z (Sum.inr a) =
      planeFactor (B (Sum.inr a)) C hC z :=
    Function.update_self (α := SignIndex s t) (β := fun i => ↥(Factor B i)) (Sum.inr a) (planeFactor (B (Sum.inr a)) C hC z)
      (fun i => (1 : Factor B i))
  exact (congrArg (fun r : Factor B (Sum.inr a) => r.val.val) he).trans
    (plane_factor_matrix (B (Sum.inr a)) C hC z)

theorem multiplicity_plane_exists (hst : s < t) : Nonempty (Fin (t-s)) :=
  ⟨⟨0, Nat.sub_pos_iff_lt.mpr hst⟩⟩
end OnePlane
end Feit.OddDOriginalRepeatedPairTensorR67
