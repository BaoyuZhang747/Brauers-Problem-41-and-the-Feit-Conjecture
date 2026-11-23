import Feit.OddDOriginalRepeatedIdentityComponentR67

/-! The original multiplicity-reduction Frobenius square.

The centralizer and its multiplicity factors are the literal Gram-preserving
matrix groups of the retained natural attachment. The reduction kernel must
be identified with the actual canonical unipotent radical. The original
rational tensor basis, fixed factor Gram forms and coefficient Frobenius
identification remain explicit applicability data.

The uniform source clauses below express MT2011 Definition6.13 and GM2020
1.1.3: the radical is maximal among closed connected normal unipotent
subgroups, and an onto regular map carries such a subgroup to one of the
same kind. For the intended algebraic closure of a finite field, preservation
of unipotence follows from preservation of p-elements. MT21.1 supplies the
regular bijective coefficient Frobenius on the actual rational group; it is
not asserted to have a regular inverse. LS3.8/3.10 supply the same tensor
complement only after the actual projection/basis dictionary is bound.

The tensor embedding square, reduction covariance, determinant-one
restriction and exact multiplicity-matrix covariance are deductions here.
No such square, sign fixedness, component fixedness, cardinality or total is
an input. Actual class/twist transport and all-class Taylor remain separate.
-/
noncomputable section
set_option Elab.async false
open scoped BigOperators Kronecker
namespace Feit.OddDOriginalRepeatedReductionFrobeniusR67
open OddDOriginalRepeatedTaylorProjectorR67 OddDOriginalRepeatedComponentModelR67
open OddDOriginalRepeatedNaturalAttachmentR67 OddDOriginalRepeatedIdentityComponentR67
universe u v
variable {K : Type u} [Field K] [IsAlgClosed K]

/-- Actual geometric unipotence and canonical radical, not arbitrary point
group predicates. Their interpretation is part of the cited-source binding. -/
structure RadicalLanguage (A : AlgebraicComponentLanguage.{u,v} K) where
  radical : {G : Type u} → [Group G] → A.Geometry G → Subgroup G
  Unipotent : {G : Type u} → [Group G] → A.Geometry G → Subgroup G → Prop

def RadicalProperties (A : AlgebraicComponentLanguage.{u,v} K)
    (R : RadicalLanguage A) {G : Type u} [Group G]
    (geometry : A.Geometry G) (H : Subgroup G) : Prop :=
  A.Closed geometry H ∧ A.Connected geometry H ∧ H.Normal ∧ R.Unipotent geometry H

/-- Uniform established clauses, with no manuscript-specific map or outcome. -/
structure PublishedRadicalLaws (A : AlgebraicComponentLanguage.{u,v} K)
    (R : RadicalLanguage A) : Prop where
  radical_properties : ∀ {G : Type u} [Group G] (g : A.Geometry G),
    RadicalProperties A R g (R.radical g)
  maximal : ∀ {G : Type u} [Group G] (g : A.Geometry G) (H : Subgroup G),
    RadicalProperties A R g H → H ≤ R.radical g
  regular_onto_image : ∀ {G H : Type u} [Group G] [Group H]
    (g : A.Geometry G) (h : A.Geometry H) (f : G →* H),
    A.Regular g h f → Function.Surjective f → ∀ U : Subgroup G,
    RadicalProperties A R g U → RadicalProperties A R h (U.map f)

theorem radical_forward (A : AlgebraicComponentLanguage.{u,v} K)
    (R : RadicalLanguage A) (laws : PublishedRadicalLaws A R)
    {G : Type u} [Group G] (geometry : A.Geometry G) (F : G →* G)
    (hregular : A.Regular geometry geometry F) (honto : Function.Surjective F) :
    (R.radical geometry).map F ≤ R.radical geometry := by
  exact laws.maximal geometry _
    (laws.regular_onto_image geometry geometry F hregular honto _
      (laws.radical_properties geometry))

section MatrixField
variable {N : Type} [Fintype N] [DecidableEq N]
variable (J X : Matrix N N K) (sigma : K →+* K)
variable (FC : orthogonalCentralizer J X →* orthogonalCentralizer J X)
variable (hmatrix : ∀ c, (FC c).val.val = c.val.val.map sigma)

/-- The literal determinant-kernel restriction of the same matrix Frobenius. -/
def matrixFrobeniusSO : naturalSO J X →* naturalSO J X where
  toFun x := ⟨FC x.val, by
    change (FC x.val).val.val.det = 1
    have hx : x.val.val.val.det = 1 := x.property
    rw [hmatrix]
    change (sigma.mapMatrix x.val.val.val).det = 1
    rw [← sigma.map_det, hx, map_one]⟩
  map_one' := Subtype.ext (map_one FC)
  map_mul' x y := Subtype.ext (map_mul FC x.val y.val)

theorem matrixFrobeniusSO_apply (x : naturalSO J X) :
    (matrixFrobeniusSO J X sigma FC hmatrix x).val = FC x.val := rfl
end MatrixField

section Tensor
variable {s t : ℕ} (lengths : SignIndex s t → ℕ)
variable (J X : Matrix (TensorIndex lengths) (TensorIndex lengths) K)
variable (B : ∀ i : SignIndex s t,
  Matrix (Fin (multiplicity i)) (Fin (multiplicity i)) K)
variable (reduce : orthogonalCentralizer J X →* (∀ i, Factor B i))
variable (embed : (∀ i, Factor B i) →* orthogonalCentralizer J X)
variable (L : PublishedNaturalTensorInput lengths J X B reduce embed)
variable (sigma : K →+* K)
variable (hB : ∀ i, (B i).map sigma = B i)

/-- Coefficient action on each actual orthogonal multiplicity factor. -/
def coefficientFactor (i : SignIndex s t) : Factor B i →* Factor B i where
  toFun g := ⟨Units.map (sigma.mapMatrix.toMonoidHom) g.val, by
    constructor
    · change (g.val.val.map sigma).transpose * B i * (g.val.val.map sigma) = B i
      have hg := congrArg (fun M => M.map sigma) g.property.1
      simpa only [Matrix.map_mul, Matrix.transpose_map, hB i] using hg
    · change g.val.val.map sigma * 0 = 0 * g.val.val.map sigma
      simp⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    change (1 : Matrix (Fin (multiplicity i)) (Fin (multiplicity i)) K).map sigma = 1
    exact sigma.mapMatrix.map_one
  map_mul' g h := Subtype.ext (map_mul (Units.map sigma.mapMatrix.toMonoidHom) g.val h.val)

theorem coefficientFactor_matrix (i : SignIndex s t) (g : Factor B i) :
    (coefficientFactor B sigma hB i g).val.val = g.val.val.map sigma := rfl

def coefficientProduct : (∀ i, Factor B i) →* (∀ i, Factor B i) where
  toFun r i := coefficientFactor B sigma hB i (r i)
  map_one' := by funext i; exact map_one (coefficientFactor B sigma hB i)
  map_mul' r z := by funext i; exact map_mul (coefficientFactor B sigma hB i) (r i) (z i)

theorem coefficientProduct_matrix (r : ∀ i, Factor B i) (i : SignIndex s t) :
    (coefficientProduct B sigma hB r i).val.val = (r i).val.val.map sigma := rfl

theorem tensor_matrix_map (r : ∀ i, Factor B i) :
    (Matrix.blockDiagonal' (fun i =>
      (1 : Matrix (Fin (lengths i)) (Fin (lengths i)) K) ⊗ₖ (r i).val.val)).map sigma =
    Matrix.blockDiagonal' (fun i =>
      (1 : Matrix (Fin (lengths i)) (Fin (lengths i)) K) ⊗ₖ
        (coefficientProduct B sigma hB r i).val.val) := by
  rw [Matrix.blockDiagonal'_map _ _ (map_zero sigma)]
  congr 1
  funext i
  ext a b
  simp only [Matrix.map_apply, Matrix.kronecker_apply, coefficientProduct_matrix]
  by_cases hab : a.1 = b.1
  · simp [Matrix.one_apply, hab]
  · simp [Matrix.one_apply, hab]

variable (FC : orthogonalCentralizer J X →* orthogonalCentralizer J X)
variable (hmatrix : ∀ c, (FC c).val.val = c.val.val.map sigma)

include L hmatrix in
theorem original_tensor_embedding_frobenius (r : ∀ i, Factor B i) :
    FC (embed r) = embed (coefficientProduct B sigma hB r) := by
  apply Subtype.ext
  apply Units.ext
  change (FC (embed r)).val.val = (embed (coefficientProduct B sigma hB r)).val.val
  rw [hmatrix, L.tensor_matrix, L.tensor_matrix]
  exact tensor_matrix_map lengths B sigma hB r

variable (A : AlgebraicComponentLanguage.{u,v} K) (R : RadicalLanguage A)
variable (geometry : A.Geometry (orthogonalCentralizer J X))

/-- SAME canonical projection and rational matrix/basis applicability.
The kernel equality is structural LS applicability, not a component/sign or
Frobenius outcome. Its original inhabitant is not manufactured here. -/
structure OriginalRationalTensorInput : Prop where
  matrix_model : A.MatrixModel (orthogonalCentralizer J X) geometry
  canonical_kernel : reduce.ker = R.radical geometry
  field_regular : A.Regular geometry geometry FC
  field_onto : Function.Surjective FC
  field_matrix : ∀ c, (FC c).val.val = c.val.val.map sigma
  fixed_factor_forms : ∀ i, (B i).map sigma = B i

variable (laws : PublishedRadicalLaws A R)
variable (M : OriginalRationalTensorInput lengths J X B reduce sigma FC A R geometry)

include laws M in
theorem original_kernel_frobenius (q : orthogonalCentralizer J X) (hq : q ∈ reduce.ker) :
    FC q ∈ reduce.ker := by
  rw [M.canonical_kernel] at hq ⊢
  exact radical_forward A R laws geometry FC M.field_regular M.field_onto
    (Subgroup.mem_map.mpr ⟨q, hq, rfl⟩)

include L laws M in
theorem original_reduction_covariance (c : orthogonalCentralizer J X) :
    reduce (FC c) = coefficientProduct B sigma M.fixed_factor_forms (reduce c) := by
  let q := c * (embed (reduce c))⁻¹
  have hq : q ∈ reduce.ker := by
    change reduce (c * (embed (reduce c))⁻¹) = 1
    rw [map_mul, map_inv, L.section_eq, mul_inv_cancel]
  have hFq : reduce (FC q) = 1 :=
    original_kernel_frobenius lengths J X B reduce sigma FC A R geometry laws M q hq
  have hfactor : c = q * embed (reduce c) := by simp [q]
  have hFc : FC c = FC q * embed (coefficientProduct B sigma M.fixed_factor_forms (reduce c)) := by
    calc
      FC c = FC (q * embed (reduce c)) := congrArg FC hfactor
      _ = FC q * embed (coefficientProduct B sigma M.fixed_factor_forms (reduce c)) := by
        rw [map_mul, original_tensor_embedding_frobenius lengths J X B reduce embed L
          sigma M.fixed_factor_forms FC M.field_matrix]
  rw [hFc, map_mul, hFq, one_mul, L.section_eq]

include L laws M in
/-- Exact hfield for the constructed determinant-one Frobenius restriction. -/
theorem original_multiplicity_frobenius (x : naturalSO J X) (i : SignIndex s t) :
    (factorMatrix B i
      (reduce (matrixFrobeniusSO J X sigma FC M.field_matrix x).val i)).val =
    ((factorMatrix B i (reduce x.val i)).val).map sigma := by
  have h := original_reduction_covariance lengths J X B reduce embed L sigma FC A R geometry laws M x.val
  exact congrArg (fun r : ∀ j, Factor B j => (r i).val.val) h

end Tensor
end Feit.OddDOriginalRepeatedReductionFrobeniusR67
