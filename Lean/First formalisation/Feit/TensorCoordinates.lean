import Feit.CliffordTensorIrreducibility
import Feit.MatchedTensorFixedness
import Feit.OrdinaryRealization
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Coordinates for actual Clifford tensors

The abstract parameter-first tensor is identified with normal-first product
coordinates. The equivalence intertwines the literal Kronecker matrices.
-/

noncomputable section
open scoped TensorProduct Kronecker BigOperators

namespace Feit.TensorCoordinates

variable {K ι κ : Type*} [Field K]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Parameter-first tensors have normal-first product coordinates. -/
def coordinateEquiv : ((κ → K) ⊗[K] (ι → K)) ≃ₗ[K] ((ι × κ) → K) :=
  (TensorProduct.piScalarRight K K (κ → K) ι).trans
    { toFun := fun f p => f p.1 p.2
      invFun := fun f i k => f (i, k)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

omit [Fintype κ] [DecidableEq κ] in
@[simp] theorem coordinateEquiv_tmul (m : κ → K) (v : ι → K) (i : ι) (k : κ) :
    coordinateEquiv (m ⊗ₜ[K] v) (i, k) = v i * m k := by
  simp [coordinateEquiv]

/-- The coordinate equivalence sends the two literal linear actions to their
normal-first Kronecker product. -/
theorem coordinateEquiv_map (A : Matrix ι ι K) (B : Matrix κ κ K)
    (t : (κ → K) ⊗[K] (ι → K)) :
    coordinateEquiv (TensorProduct.map (Matrix.toLin' B) (Matrix.toLin' A) t) =
      Matrix.toLin' (A ⊗ₖ B) (coordinateEquiv t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m v =>
      ext ⟨i, k⟩
      simp only [TensorProduct.map_tmul, coordinateEquiv_tmul,
        Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      ring
  | add x y hx hy => simp only [map_add, hx, hy]

variable {G : Type*} [Monoid G]

/-- An exact representation equivalence once both actions are written in the
same actual matrices. This imposes no irreducibility condition. -/
def representationEquiv
    (σ : Representation K G ((κ → K) ⊗[K] (ι → K)))
    (τ : Representation K G ((ι × κ) → K))
    (A : G → Matrix ι ι K) (B : G → Matrix κ κ K)
    (hσ : ∀ g m v, σ g (m ⊗ₜ[K] v) =
      Matrix.toLin' (B g) m ⊗ₜ[K] Matrix.toLin' (A g) v)
    (hτ : ∀ g, τ g = Matrix.toLin' (A g ⊗ₖ B g)) : Representation.Equiv σ τ where
  toLinearEquiv := coordinateEquiv
  isIntertwining' g := by
    apply LinearMap.ext
    intro t
    change coordinateEquiv (σ g t) = τ g (coordinateEquiv t)
    rw [hτ]
    have hmap : σ g = TensorProduct.map (Matrix.toLin' (B g)) (Matrix.toLin' (A g)) := by
      apply TensorProduct.ext'
      intro m v
      exact hσ g m v
    rw [hmap]
    exact coordinateEquiv_map _ _ _

section MatrixIrreducibility

open Feit.ProjectiveTensorEquivalence Feit.MatchedTensorFixedness

variable {Q N H : Type*} [Group H] [Finite H] [Monoid N]

/-- Actual matrix units act as invertible linear operators. -/
def matrixOperators (B : Q → (Matrix κ κ K)ˣ) : Q → (Module.End K (κ → K))ˣ :=
  fun q => Units.map Matrix.toLinAlgEquiv'.toMonoidHom (B q)

/-- A literal tensor action is irreducible when its normal factor is ordinary
irreducible and its quotient parameter has no proper invariant subspace. -/
theorem matrixTensor_irreducible [Nonempty ι]
    (ρ : Representation ℂ N (ι → ℂ)) [Representation.IsIrreducible ρ]
    (π : H → Q) (hπ : Function.Surjective π) (j : N → H)
    (P : H → (Matrix ι ι ℂ)ˣ) (B : Q → (Matrix κ κ ℂ)ˣ)
    (hPN : ∀ n, (P (j n) : Matrix ι ι ℂ) = LinearMap.toMatrixAlgEquiv' (ρ n))
    (hBN : ∀ n, (B (π (j n)) : Matrix κ κ ℂ) = 1)
    (hB : IsProjectivelyIrreducible (matrixOperators B))
    (σ : Representation ℂ H ((ι × κ) → ℂ))
    (hσ : ∀ g, σ g = Matrix.toLin' ((P g : Matrix ι ι ℂ) ⊗ₖ
      (B (π g) : Matrix κ κ ℂ))) : Representation.IsIrreducible σ := by
  let : Nontrivial (κ → ℂ) := hB.1
  let i₀ : ι := Classical.choice inferInstance
  have hinj : Function.Injective (fun m : κ → ℂ => fun p : ι × κ => m p.2) := by
    intro m n h
    funext k
    exact congrFun h (i₀, k)
  let : Nontrivial ((ι × κ) → ℂ) := hinj.nontrivial
  apply Feit.irreducible_of_endomorphisms_zero_or_surjective σ
  intro X
  let A := LinearMap.toMatrix' X.toLinearMap
  have hA : ∀ g, A * ((P g : Matrix ι ι ℂ) ⊗ₖ (B (π g) : Matrix κ κ ℂ)) =
      ((P g : Matrix ι ι ℂ) ⊗ₖ (B (π g) : Matrix κ κ ℂ)) * A := by
    intro g
    have he := congrArg LinearMap.toMatrix' (X.isIntertwining' g)
    rw [hσ] at he
    simpa only [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin'] using he
  obtain ⟨U, hU⟩ := exists_eq_one_kronecker_of_intertwines_irreducible ρ A (by
    intro n
    simpa only [hPN n, hBN n] using hA (j n))
  have hcomm : ∀ q, U * (B q : Matrix κ κ ℂ) = (B q : Matrix κ κ ℂ) * U := by
    intro q
    obtain ⟨g, rfl⟩ := hπ q
    apply multiplicity_intertwiner_of_tensor (P g) _ _ U
    simpa only [hU] using hA g
  have hstable : ∀ (q : Q) (m : κ → ℂ), m ∈ (Matrix.toLin' U).range →
      (matrixOperators B q : Module.End ℂ (κ → ℂ)) m ∈ (Matrix.toLin' U).range := by
    rintro q m ⟨u, rfl⟩
    refine ⟨Matrix.toLin' (B q : Matrix κ κ ℂ) u, ?_⟩
    have he := congrArg Matrix.toLin' (hcomm q)
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul] at he
    exact LinearMap.congr_fun he u
  obtain hzero | htop := hB.2 (Matrix.toLin' U).range hstable
  · left
    have hU0 : U = 0 := by
      apply Matrix.toLin'.injective
      simpa only [map_zero] using LinearMap.range_eq_bot.mp hzero
    apply Representation.IntertwiningMap.ext
    apply LinearMap.toMatrix'.injective
    change A = LinearMap.toMatrix' 0
    simp [hU, hU0]
  · right
    have hsurj : Function.Surjective (Matrix.toLin' U) := LinearMap.range_eq_top.mp htop
    intro v
    choose u hu using fun i : ι => hsurj (fun k => v (i, k))
    refine ⟨fun p => u p.1 p.2, ?_⟩
    have hX : X.toLinearMap = Matrix.toLin' ((1 : Matrix ι ι ℂ) ⊗ₖ U) := by
      apply LinearMap.toMatrix'.injective
      simpa only [LinearMap.toMatrix'_toLin'] using hU
    change X.toLinearMap _ = v
    rw [hX]
    ext ⟨i, k⟩
    have hi := congrFun (hu i) k
    simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul] using hi

end MatrixIrreducibility

section MappedTensor

open Feit.ProjectiveCochains Feit.ProjectiveTensor Feit.MatchedTensorFixedness

variable {Q N H : Type*} [Monoid Q] [Monoid N] [Group H] [Finite H]

/-- Irreducibility of the actual coefficient-mapped tensor representation.
Its ordinary multiplication law comes from the two inverse matrix factors. -/
theorem mappedTensorRepresentation_irreducible [Nonempty ι]
    (τ : K →+* ℂ) (ρ : Representation ℂ N (ι → ℂ)) [Representation.IsIrreducible ρ]
    (π : H →* Q) (hπ : Function.Surjective π) (j : N →* H)
    (f : Q → Q → Kˣ) (P : H → (Matrix ι ι K)ˣ) (B : Q → (Matrix κ κ K)ˣ)
    (hP : HasMatrixFactor (fun g h => f (π g) (π h)) (fun g => (P g : Matrix ι ι K)))
    (hB : HasMatrixFactor (fun q r => (f q r)⁻¹) (fun q => (B q : Matrix κ κ K)))
    (hPN : ∀ n, (matrixUnitMap τ (P (j n)) : Matrix ι ι ℂ) =
      LinearMap.toMatrixAlgEquiv' (ρ n))
    (hπN : ∀ n, π (j n) = 1) (hB1 : B 1 = 1)
    (hirr : IsProjectivelyIrreducible (matrixOperators (fun q => matrixUnitMap τ (B q)))) :
    Representation.IsIrreducible
      (mappedTensorRepresentation τ (fun g h => f (π g) (π h)) P (fun g => B (π g))
        hP (matrixFactor_comap π _ _ hB)) := by
  apply matrixTensor_irreducible ρ π hπ j
    (fun g => matrixUnitMap τ (P g)) (fun q => matrixUnitMap τ (B q)) hPN
    (fun n => by simp [hπN n, hB1]) hirr
  intro g
  rfl

end MappedTensor

end Feit.TensorCoordinates

namespace Feit.CliffordHom.InverseParameter

variable {K G ι κ : Type*} [Field K] [Group G]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {N : Subgroup G} [N.Normal] {ρ : Representation K N (ι → K)}
  {P : Extension N ρ} (B : InverseParameter P (κ → K))

/-- The actual Clifford tensor in normal-first matrix coordinates. The
ordinary multiplication law is inherited from the proved factor cancellation. -/
def coordinateRepresentation : Representation K G ((ι × κ) → K) :=
  (TensorCoordinates.coordinateEquiv.conjAlgEquiv K).toMonoidHom.comp B.tensorRepresentation

/-- The exact coordinate change for the actual parameter-first Clifford tensor. -/
def coordinateRepresentationEquiv :
    Representation.Equiv B.tensorRepresentation B.coordinateRepresentation :=
  .mk TensorCoordinates.coordinateEquiv (fun g => by
    ext t
    simp [coordinateRepresentation, LinearEquiv.conjAlgEquiv_apply])

/-- Its literal matrix is the normal projective matrix tensor the parameter
matrix, in that order. -/
theorem coordinateRepresentation_apply (g : G) :
    B.coordinateRepresentation g = Matrix.toLin'
      (LinearMap.toMatrix' (P.projective g).toLinearMap ⊗ₖ
        LinearMap.toMatrix' (B.operators (QuotientGroup.mk' N g) : Module.End K (κ → K))) := by
  apply LinearMap.ext
  intro x
  obtain ⟨t, rfl⟩ := TensorCoordinates.coordinateEquiv.surjective x
  change TensorCoordinates.coordinateEquiv
    (B.tensorRepresentation g (TensorCoordinates.coordinateEquiv.symm
      (TensorCoordinates.coordinateEquiv t))) = _
  rw [LinearEquiv.symm_apply_apply]
  have hmap : B.tensorRepresentation g = TensorProduct.map
      (Matrix.toLin' (LinearMap.toMatrix'
        (B.operators (QuotientGroup.mk' N g) : Module.End K (κ → K))))
      (Matrix.toLin' (LinearMap.toMatrix' (P.projective g).toLinearMap)) := by
    simp only [Matrix.toLin'_toMatrix']
    rfl
  rw [hmap]
  exact TensorCoordinates.coordinateEquiv_map _ _ _

/-- The exact equivalence to the existing inverse-factor matrix tensor
constructor, for matrices that express the given actual operators. -/
def tensorRepresentationOfUnitsEquiv
    (f : G → G → Kˣ) (A : G → (Matrix ι ι K)ˣ) (C : G → (Matrix κ κ K)ˣ)
    (hA : ProjectiveCochains.HasMatrixFactor f (fun g => (A g : Matrix ι ι K)))
    (hC : ProjectiveCochains.HasMatrixFactor (fun g h => (f g h)⁻¹)
      (fun g => (C g : Matrix κ κ K)))
    (hAmat : ∀ g, (A g : Matrix ι ι K) = LinearMap.toMatrix' (P.projective g).toLinearMap)
    (hCmat : ∀ g, (C g : Matrix κ κ K) =
      LinearMap.toMatrix' (B.operators (QuotientGroup.mk' N g) : Module.End K (κ → K))) :
    Representation.Equiv B.tensorRepresentation
      (ProjectiveTensor.tensorRepresentationOfUnits f A C hA hC) :=
  TensorCoordinates.representationEquiv B.tensorRepresentation
    (ProjectiveTensor.tensorRepresentationOfUnits f A C hA hC)
    (fun g => (A g : Matrix ι ι K)) (fun g => (C g : Matrix κ κ K))
    (fun g m v => by
      rw [hAmat, hCmat, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
      rfl)
    (fun _ => rfl)

end Feit.CliffordHom.InverseParameter

namespace Feit.CliffordHom.InverseParameter

variable {G ι κ : Type*} [Group G] [Finite G]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {N : Subgroup G} [N.Normal] {ρ : Representation ℂ N (ι → ℂ)}
  [Representation.IsIrreducible ρ]
  {P : Extension N ρ} (B : InverseParameter P (κ → ℂ))

/-- The proved Clifford tensor irreducibility transports to its literal
normal-first matrix coordinates. -/
theorem coordinateRepresentation_irreducible (hB : IsProjectivelyIrreducible B.operators) :
    Representation.IsIrreducible B.coordinateRepresentation := by
  let := B.tensorRepresentation_irreducible hB
  exact Feit.isIrreducible_of_representationEquiv B.coordinateRepresentationEquiv.symm

end Feit.CliffordHom.InverseParameter
