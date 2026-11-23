import Feit.ProjectiveTensor
import Feit.SchurScalar
import Feit.CharacterHom

/-!
# Intertwiners and coefficient changes of projective tensors

Literal matrix calculations for the Clifford tensor construction. Multiplicity
spaces are allowed to have different dimensions. The coefficientwise tensor
compatibility does not assume a character or field-equality assertion.
-/

namespace Feit.ProjectiveTensorEquivalence

open scoped Kronecker
open Feit.ProjectiveTensor

variable {K : Type*} [Field K]
variable {ι κ ν : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Applying a coefficient automorphism commutes with Kronecker products. -/
theorem map_kronecker (σ : K ≃+* K) (A : Matrix ι ι K) (B : Matrix κ κ K) :
    (A ⊗ₖ B).map σ = A.map σ ⊗ₖ B.map σ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  exact map_mul σ (A i j) (B k l)

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] in
/-- The upper coefficient return and a twisted multiplicity intertwiner
combine into an actual intertwiner of the ordinary tensor matrices. -/
theorem coefficient_tensor_intertwiner
    (σ : K ≃+* K) (a : K) (P T : Matrix ι ι K)
    (B : Matrix κ κ K) (C : Matrix ν ν K) (U : Matrix ν κ K)
    (hP : T * P.map σ = a • P * T)
    (hU : U * (a • B.map σ) = C * U) :
    (T ⊗ₖ U) * (P ⊗ₖ B).map σ = (P ⊗ₖ C) * (T ⊗ₖ U) := by
  rw [map_kronecker, ← Matrix.mul_kronecker_mul, hP,
    Matrix.smul_mul, Matrix.smul_kronecker, ← Matrix.kronecker_smul,
    ← Matrix.mul_smul, hU, Matrix.mul_kronecker_mul]

/-- A rectangular matrix block fixes the two multiplicity indices. -/
def matrixBlock (X : Matrix (ι × ν) (ι × κ) K) (l : ν) (k : κ) : Matrix ι ι K :=
  fun i j => X (i, l) (j, k)

omit [DecidableEq ι] [Fintype ν] [DecidableEq ν] in
theorem block_mul_kronecker_one (X : Matrix (ι × ν) (ι × κ) K)
    (A : Matrix ι ι K) (l : ν) (k : κ) :
    matrixBlock (X * (A ⊗ₖ (1 : Matrix κ κ K))) l k = matrixBlock X l k * A := by
  ext i j
  simp [matrixBlock, Matrix.mul_apply, ← Finset.univ_product_univ,
    Finset.sum_product, Matrix.one_apply, mul_ite]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem block_kronecker_one_mul (X : Matrix (ι × ν) (ι × κ) K)
    (A : Matrix ι ι K) (l : ν) (k : κ) :
    matrixBlock ((A ⊗ₖ (1 : Matrix ν ν K)) * X) l k = A * matrixBlock X l k := by
  ext i j
  simp [matrixBlock, Matrix.mul_apply, ← Finset.univ_product_univ,
    Finset.sum_product, Matrix.one_apply, ite_mul]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] in
/-- Scalar normal-coordinate blocks reassemble to the identity tensor a
literal rectangular multiplicity matrix. -/
theorem exists_eq_one_kronecker_of_scalar_blocks
    (X : Matrix (ι × ν) (ι × κ) K)
    (h : ∀ l k, ∃ a : K, matrixBlock X l k = a • (1 : Matrix ι ι K)) :
    ∃ U : Matrix ν κ K, X = (1 : Matrix ι ι K) ⊗ₖ U := by
  classical
  choose U hU using h
  refine ⟨U, ?_⟩
  ext ⟨i, l⟩ ⟨j, k⟩
  have he := congrArg (fun M : Matrix ι ι K => M i j) (hU l k)
  change X (i, l) (j, k) = (1 : Matrix ι ι K) i j * U l k
  simpa [matrixBlock, mul_comm] using he

omit [Fintype κ] [DecidableEq κ] in
/-- A nonzero-dimensional invertible left factor can be cancelled from a
Kronecker equality, including rectangular right factors. -/
theorem kronecker_left_injective [Nonempty ι] (A : (Matrix ι ι K)ˣ)
    {B C : Matrix ν κ K} (h : (A : Matrix ι ι K) ⊗ₖ B = (A : Matrix ι ι K) ⊗ₖ C) :
    B = C := by
  have he := congrArg (fun X : Matrix (ι × ν) (ι × κ) K =>
    ((↑A⁻¹ : Matrix ι ι K) ⊗ₖ (1 : Matrix ν ν K)) * X) h
  simp only [← Matrix.mul_kronecker_mul, Units.inv_mul, Matrix.one_mul] at he
  obtain ⟨i⟩ := ‹Nonempty ι›
  ext l k
  have hd := congrArg (fun X : Matrix (ι × ν) (ι × κ) K => X (i, l) (i, k)) he
  simpa only [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul] using hd

omit [DecidableEq κ] in
/-- Once the tensor intertwiner has its forced shape, its multiplicity
matrix satisfies the actual projective intertwining equation. -/
theorem multiplicity_intertwiner_of_tensor [Nonempty ι]
    (P : (Matrix ι ι K)ˣ) (B : Matrix κ κ K) (C : Matrix ν ν K)
    (U : Matrix ν κ K)
    (h : ((1 : Matrix ι ι K) ⊗ₖ U) * ((P : Matrix ι ι K) ⊗ₖ B) =
      ((P : Matrix ι ι K) ⊗ₖ C) * ((1 : Matrix ι ι K) ⊗ₖ U)) :
    U * B = C * U := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one] at h
  exact kronecker_left_injective P h

/-- Schur's lemma applied to every normal-coordinate block forces the shape
of an actual tensor intertwiner. Irreducibility is a genuine representation
hypothesis, not an assumed injectivity of the tensor parametrisation. -/
theorem exists_eq_one_kronecker_of_intertwines_irreducible
    {N : Type*} [Monoid N] (ρ : Representation ℂ N (ι → ℂ))
    [Representation.IsIrreducible ρ]
    (X : Matrix (ι × ν) (ι × κ) ℂ)
    (hX : ∀ n, X * (LinearMap.toMatrixAlgEquiv' (ρ n) ⊗ₖ (1 : Matrix κ κ ℂ)) =
      (LinearMap.toMatrixAlgEquiv' (ρ n) ⊗ₖ (1 : Matrix ν ν ℂ)) * X) :
    ∃ U : Matrix ν κ ℂ, X = (1 : Matrix ι ι ℂ) ⊗ₖ U := by
  apply exists_eq_one_kronecker_of_scalar_blocks
  intro l k
  apply Feit.scalar_matrix_of_commutes ρ (matrixBlock X l k)
  intro n
  have h := congrArg (fun Y : Matrix (ι × ν) (ι × κ) ℂ => matrixBlock Y l k) (hX n)
  simpa only [block_mul_kronecker_one, block_kronecker_one_mul] using h

/-- The inverse of an actual rectangular intertwiner intertwines in the
opposite direction. -/
theorem inverse_intertwines
    (X : Matrix ν κ K) (Y : Matrix κ ν K)
    (hXY : X * Y = 1) (hYX : Y * X = 1)
    (A : Matrix κ κ K) (B : Matrix ν ν K) (h : X * A = B * X) :
    Y * B = A * Y := by
  calc
    Y * B = Y * B * (X * Y) := by rw [hXY, Matrix.mul_one]
    _ = Y * (B * X) * Y := by simp only [Matrix.mul_assoc]
    _ = Y * (X * A) * Y := by rw [← h]
    _ = (Y * X) * A * Y := by simp only [Matrix.mul_assoc]
    _ = A * Y := by rw [hYX, Matrix.one_mul]

/-- An invertible tensor intertwiner yields actual inverse multiplicity
matrices, using irreducibility only on the normal factor. -/
theorem multiplicity_matrices_of_tensor_equiv [Nonempty ι]
    {N G : Type*} [Monoid N]
    (ρ : Representation ℂ N (ι → ℂ)) [Representation.IsIrreducible ρ]
    (P : G → (Matrix ι ι ℂ)ˣ) (B : G → Matrix κ κ ℂ) (C : G → Matrix ν ν ℂ)
    (X : Matrix (ι × ν) (ι × κ) ℂ) (Y : Matrix (ι × κ) (ι × ν) ℂ)
    (hXY : X * Y = 1) (hYX : Y * X = 1)
    (hXN : ∀ n, X * (LinearMap.toMatrixAlgEquiv' (ρ n) ⊗ₖ (1 : Matrix κ κ ℂ)) =
      (LinearMap.toMatrixAlgEquiv' (ρ n) ⊗ₖ (1 : Matrix ν ν ℂ)) * X)
    (hX : ∀ g, X * ((P g : Matrix ι ι ℂ) ⊗ₖ B g) =
      ((P g : Matrix ι ι ℂ) ⊗ₖ C g) * X) :
    ∃ U : Matrix ν κ ℂ, ∃ V : Matrix κ ν ℂ,
      U * V = 1 ∧ V * U = 1 ∧ ∀ g, U * B g = C g * U := by
  obtain ⟨U, hU⟩ := exists_eq_one_kronecker_of_intertwines_irreducible ρ X hXN
  have hYN : ∀ n, Y * (LinearMap.toMatrixAlgEquiv' (ρ n) ⊗ₖ (1 : Matrix ν ν ℂ)) =
      (LinearMap.toMatrixAlgEquiv' (ρ n) ⊗ₖ (1 : Matrix κ κ ℂ)) * Y := by
    intro n
    exact inverse_intertwines X Y hXY hYX _ _ (hXN n)
  obtain ⟨V, hV⟩ := exists_eq_one_kronecker_of_intertwines_irreducible ρ Y hYN
  refine ⟨U, V, ?_, ?_, ?_⟩
  · have he := hXY
    rw [hU, hV, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at he
    apply kronecker_left_injective (1 : (Matrix ι ι ℂ)ˣ)
    simpa only [Units.val_one, Matrix.one_kronecker_one] using he
  · have he := hYX
    rw [hV, hU, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at he
    apply kronecker_left_injective (1 : (Matrix ι ι ℂ)ˣ)
    simpa only [Units.val_one, Matrix.one_kronecker_one] using he
  · intro g
    apply multiplicity_intertwiner_of_tensor (P g) (B g) (C g) U
    simpa only [hU] using hX g

/-- Cancellation produces a genuine linear equivalence of multiplicity
spaces which intertwines every projective matrix. -/
theorem nonempty_multiplicity_equiv_of_tensor_equiv [Nonempty ι]
    {N G : Type*} [Monoid N]
    (ρ : Representation ℂ N (ι → ℂ)) [Representation.IsIrreducible ρ]
    (P : G → (Matrix ι ι ℂ)ˣ) (B : G → Matrix κ κ ℂ) (C : G → Matrix ν ν ℂ)
    (X : Matrix (ι × ν) (ι × κ) ℂ) (Y : Matrix (ι × κ) (ι × ν) ℂ)
    (hXY : X * Y = 1) (hYX : Y * X = 1)
    (hXN : ∀ n, X * (LinearMap.toMatrixAlgEquiv' (ρ n) ⊗ₖ (1 : Matrix κ κ ℂ)) =
      (LinearMap.toMatrixAlgEquiv' (ρ n) ⊗ₖ (1 : Matrix ν ν ℂ)) * X)
    (hX : ∀ g, X * ((P g : Matrix ι ι ℂ) ⊗ₖ B g) =
      ((P g : Matrix ι ι ℂ) ⊗ₖ C g) * X) :
    ∃ e : (κ → ℂ) ≃ₗ[ℂ] (ν → ℂ),
      ∀ g, e.toLinearMap.comp (Matrix.toLin' (B g)) =
        (Matrix.toLin' (C g)).comp e.toLinearMap := by
  obtain ⟨U, V, hUV, hVU, hU⟩ :=
    multiplicity_matrices_of_tensor_equiv ρ P B C X Y hXY hYX hXN hX
  refine ⟨Matrix.toLin'OfInv hVU hUV, ?_⟩
  intro g
  change (Matrix.toLin' U).comp (Matrix.toLin' (B g)) =
    (Matrix.toLin' (C g)).comp (Matrix.toLin' U)
  rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hU g]

/-- A genuine linear equivalence of tensor actions restricts on the normal
group to a matrix centralizer, from which the multiplicity equivalence follows. -/
theorem multiplicity_equiv_of_linear_tensor_equiv [Nonempty ι]
    {N G : Type*} [Monoid N] [Monoid G]
    (ρ : Representation ℂ N (ι → ℂ)) [Representation.IsIrreducible ρ]
    (j : N →* G) (P : G → (Matrix ι ι ℂ)ˣ)
    (B : G → Matrix κ κ ℂ) (C : G → Matrix ν ν ℂ)
    (hPN : ∀ n, (P (j n) : Matrix ι ι ℂ) = LinearMap.toMatrixAlgEquiv' (ρ n))
    (hBN : ∀ n, B (j n) = 1) (hCN : ∀ n, C (j n) = 1)
    (e : ((ι × κ) → ℂ) ≃ₗ[ℂ] ((ι × ν) → ℂ))
    (he : ∀ g, e.toLinearMap.comp (Matrix.toLin' ((P g : Matrix ι ι ℂ) ⊗ₖ B g)) =
      (Matrix.toLin' ((P g : Matrix ι ι ℂ) ⊗ₖ C g)).comp e.toLinearMap) :
    ∃ u : (κ → ℂ) ≃ₗ[ℂ] (ν → ℂ),
      ∀ g, u.toLinearMap.comp (Matrix.toLin' (B g)) =
        (Matrix.toLin' (C g)).comp u.toLinearMap := by
  let X := LinearMap.toMatrix' e.toLinearMap
  let Y := LinearMap.toMatrix' e.symm.toLinearMap
  have hXY : X * Y = 1 := by
    dsimp [X, Y]
    rw [← LinearMap.toMatrix'_comp, e.comp_symm, LinearMap.toMatrix'_id]
  have hYX : Y * X = 1 := by
    dsimp [X, Y]
    rw [← LinearMap.toMatrix'_comp, e.symm_comp, LinearMap.toMatrix'_id]
  have hX : ∀ g, X * ((P g : Matrix ι ι ℂ) ⊗ₖ B g) =
      ((P g : Matrix ι ι ℂ) ⊗ₖ C g) * X := by
    intro g
    have h := congrArg LinearMap.toMatrix' (he g)
    simpa only [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin'] using h
  have hXN : ∀ n, X * (LinearMap.toMatrixAlgEquiv' (ρ n) ⊗ₖ (1 : Matrix κ κ ℂ)) =
      (LinearMap.toMatrixAlgEquiv' (ρ n) ⊗ₖ (1 : Matrix ν ν ℂ)) * X := by
    intro n
    simpa only [hPN n, hBN n, hCN n] using hX (j n)
  exact nonempty_multiplicity_equiv_of_tensor_equiv ρ P B C X Y hXY hYX hXN hX

/-- Injectivity on equivalence classes for the actual tensor representation
construction, proved from its irreducible normal factor. -/
theorem multiplicity_equiv_of_tensor_representationEquiv [Nonempty ι]
    {N G : Type*} [Monoid N] [Monoid G]
    (ρ : Representation ℂ N (ι → ℂ)) [Representation.IsIrreducible ρ]
    (j : N →* G) (f : G → G → ℂˣ) (P : G → (Matrix ι ι ℂ)ˣ)
    (B : G → (Matrix κ κ ℂ)ˣ) (C : G → (Matrix ν ν ℂ)ˣ)
    (hP : Feit.ProjectiveCochains.HasMatrixFactor f (fun g => (P g : Matrix ι ι ℂ)))
    (hB : Feit.ProjectiveCochains.HasMatrixFactor (fun g h => (f g h)⁻¹)
      (fun g => (B g : Matrix κ κ ℂ)))
    (hC : Feit.ProjectiveCochains.HasMatrixFactor (fun g h => (f g h)⁻¹)
      (fun g => (C g : Matrix ν ν ℂ)))
    (hPN : ∀ n, (P (j n) : Matrix ι ι ℂ) = LinearMap.toMatrixAlgEquiv' (ρ n))
    (hBN : ∀ n, (B (j n) : Matrix κ κ ℂ) = 1)
    (hCN : ∀ n, (C (j n) : Matrix ν ν ℂ) = 1)
    (e : Representation.Equiv (tensorRepresentationOfUnits f P B hP hB)
      (tensorRepresentationOfUnits f P C hP hC)) :
    ∃ u : (κ → ℂ) ≃ₗ[ℂ] (ν → ℂ),
      ∀ g, u.toLinearMap.comp (Matrix.toLin' (B g : Matrix κ κ ℂ)) =
        (Matrix.toLin' (C g : Matrix ν ν ℂ)).comp u.toLinearMap :=
  multiplicity_equiv_of_linear_tensor_equiv ρ j P (fun g => (B g : Matrix κ κ ℂ))
    (fun g => (C g : Matrix ν ν ℂ)) hPN hBN hCN e.toLinearEquiv e.isIntertwining'

/-- Equality of the ordinary tensor characters yields multiplicity equivalence
when the first tensor representation is irreducible. The target tensor need
not be separately assumed irreducible. -/
theorem multiplicity_equiv_of_tensor_character_eq [Nonempty ι]
    {N G : Type*} [Monoid N] [Group G] [Finite G]
    (ρ : Representation ℂ N (ι → ℂ)) [Representation.IsIrreducible ρ]
    (j : N →* G) (f : G → G → ℂˣ) (P : G → (Matrix ι ι ℂ)ˣ)
    (B : G → (Matrix κ κ ℂ)ˣ) (C : G → (Matrix ν ν ℂ)ˣ)
    (hP : Feit.ProjectiveCochains.HasMatrixFactor f (fun g => (P g : Matrix ι ι ℂ)))
    (hB : Feit.ProjectiveCochains.HasMatrixFactor (fun g h => (f g h)⁻¹)
      (fun g => (B g : Matrix κ κ ℂ)))
    (hC : Feit.ProjectiveCochains.HasMatrixFactor (fun g h => (f g h)⁻¹)
      (fun g => (C g : Matrix ν ν ℂ)))
    (hPN : ∀ n, (P (j n) : Matrix ι ι ℂ) = LinearMap.toMatrixAlgEquiv' (ρ n))
    (hBN : ∀ n, (B (j n) : Matrix κ κ ℂ) = 1)
    (hCN : ∀ n, (C (j n) : Matrix ν ν ℂ) = 1)
    [Representation.IsIrreducible (tensorRepresentationOfUnits f P B hP hB)]
    (hchar : (tensorRepresentationOfUnits f P B hP hB).character =
      (tensorRepresentationOfUnits f P C hP hC).character) :
    ∃ u : (κ → ℂ) ≃ₗ[ℂ] (ν → ℂ),
      ∀ g, u.toLinearMap.comp (Matrix.toLin' (B g : Matrix κ κ ℂ)) =
        (Matrix.toLin' (C g : Matrix ν ν ℂ)).comp u.toLinearMap := by
  obtain ⟨e⟩ := Feit.nonempty_representationEquiv_of_character_eq_of_irreducible_left
    (tensorRepresentationOfUnits f P B hP hB) (tensorRepresentationOfUnits f P C hP hC) hchar
  exact multiplicity_equiv_of_tensor_representationEquiv ρ j f P B C hP hB hC hPN hBN hCN e

end Feit.ProjectiveTensorEquivalence
