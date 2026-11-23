import Feit.ScalarExtensionHom
import Feit.CliffordEvaluation

/-!
# Evaluation and extension of coefficients

Evaluation is the literal map `f ⊗ v ↦ f v`. The scalar-extension maps here
are for representations already defined over the smaller coefficient field.
-/

noncomputable section

open scoped TensorProduct

namespace Feit

section Evaluation

variable {K G V W : Type*} [Field K] [Monoid G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Literal evaluation of an equivariant map on a vector, over any field. -/
def coefficientEvaluation (ρ : Representation K G V) (σ : Representation K G W) :
    Representation.IntertwiningMap ρ σ ⊗[K] V →ₗ[K] W :=
  TensorProduct.lift (Representation.IntertwiningMap.toLinearMapl (ρ := ρ) (σ := σ))

@[simp]
theorem coefficientEvaluation_tmul (ρ : Representation K G V) (σ : Representation K G W)
    (f : Representation.IntertwiningMap ρ σ) (v : V) :
    coefficientEvaluation ρ σ (TensorProduct.tmul K f v) = f v := rfl

end Evaluation

section Coordinates

variable {K L G m n : Type*} [Field K] [Field L] [Algebra K L]
  [Monoid G] [Fintype G] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [Fintype G] in
theorem mapped_intertwinerEquations_eq
    (ρ : Representation K G (m → K)) (σ : Representation K G (n → K)) :
    intertwinerEquations
        (fun g => (LinearMap.toMatrix' (ρ g)).map (algebraMap K L))
        (fun g => (LinearMap.toMatrix' (σ g)).map (algebraMap K L)) =
      intertwinerEquations
        (fun g => LinearMap.toMatrix' (coordinateScalarExtension (algebraMap K L) ρ g))
        (fun g => LinearMap.toMatrix' (coordinateScalarExtension (algebraMap K L) σ g)) := by
  congr 1
  · funext g
    exact (toMatrix_coordinateScalarExtension _ _ g).symm
  · funext g
    exact (toMatrix_coordinateScalarExtension _ _ g).symm

/-- A computational form of the Hom scalar-extension isomorphism: kernel
identifications are made by subtype maps, so their values remain explicit. -/
def explicitHomScalarExtensionEquiv
    (ρ : Representation K G (m → K)) (σ : Representation K G (n → K)) :
    L ⊗[K] Representation.IntertwiningMap ρ σ ≃ₗ[L]
      Representation.IntertwiningMap (coordinateScalarExtension (algebraMap K L) ρ)
        (coordinateScalarExtension (algebraMap K L) σ) :=
  ((intertwiningMapEquivEquationsKer ρ σ).baseChange K L _ _).trans
    ((intertwinerEquationsBaseChangeEquiv (L := L)
      (fun g => LinearMap.toMatrix' (ρ g)) (fun g => LinearMap.toMatrix' (σ g))).trans
      ((LinearEquiv.ofEq _ _ (congrArg LinearMap.ker
        (mapped_intertwinerEquations_eq (L := L) ρ σ))).trans
        (intertwiningMapEquivEquationsKer
          (coordinateScalarExtension (algebraMap K L) ρ)
          (coordinateScalarExtension (algebraMap K L) σ)).symm))

/-- On pure tensors the checked Hom base-change isomorphism is exactly
entrywise coefficient extension and scalar multiplication. -/
theorem explicitHomScalarExtensionEquiv_tmul_matrix
    (ρ : Representation K G (m → K)) (σ : Representation K G (n → K))
    (a : L) (f : Representation.IntertwiningMap ρ σ) :
    LinearMap.toMatrix'
        ((explicitHomScalarExtensionEquiv (L := L) ρ σ)
          (TensorProduct.tmul K a f)).toLinearMap =
      a • (LinearMap.toMatrix' f.toLinearMap).map (algebraMap K L) := by
  ext i j
  simp [explicitHomScalarExtensionEquiv, intertwiningMapEquivEquationsKer,
    intertwinerEquationsBaseChangeEquiv, finiteEquationsKernelBaseChangeEquiv,
    kernelEquivOfCommuting, LinearEquiv.baseChange_tmul,
    LinearEquiv.trans_apply]
  change (TensorProduct.piScalarRight K L L (n × m)
    (TensorProduct.tmul K a (fun p : n × m => f (Pi.single p.2 1) p.1))) (i, j) =
      a * algebraMap K L (f (Pi.single j 1) i)
  simp [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
    Algebra.smul_def, mul_comm]

/-- The pure-tensor Hom map acts on coefficient-extended vectors as expected. -/
theorem explicitHomScalarExtensionEquiv_tmul_apply
    (ρ : Representation K G (m → K)) (σ : Representation K G (n → K))
    (a : L) (f : Representation.IntertwiningMap ρ σ) (v : m → K) :
    explicitHomScalarExtensionEquiv (L := L) ρ σ (TensorProduct.tmul K a f)
        (fun j => algebraMap K L (v j)) =
      fun i => a * algebraMap K L (f v i) := by
  change (explicitHomScalarExtensionEquiv (L := L) ρ σ
    (TensorProduct.tmul K a f)).toLinearMap (fun j => algebraMap K L (v j)) = _
  rw [← LinearMap.toMatrix'_mulVec
    (explicitHomScalarExtensionEquiv (L := L) ρ σ (TensorProduct.tmul K a f)).toLinearMap,
    explicitHomScalarExtensionEquiv_tmul_matrix, Matrix.smul_mulVec]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 1
  exact (RingHom.map_mulVec (algebraMap K L) (LinearMap.toMatrix' f.toLinearMap) v i).symm.trans
    (congrArg (algebraMap K L) (congrFun (LinearMap.toMatrix'_mulVec f.toLinearMap v) i))

/-- Scalar extension of the source of evaluation, with both factors extended. -/
def evaluationSourceBaseChangeEquiv
    (ρ : Representation K G (m → K)) (σ : Representation K G (n → K)) :
    L ⊗[K] (Representation.IntertwiningMap ρ σ ⊗[K] (m → K)) ≃ₗ[L]
      (Representation.IntertwiningMap (coordinateScalarExtension (algebraMap K L) ρ)
        (coordinateScalarExtension (algebraMap K L) σ) ⊗[L] (m → L)) :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange K L
    (Representation.IntertwiningMap ρ σ) (m → K)).trans
      (TensorProduct.congr (explicitHomScalarExtensionEquiv (L := L) ρ σ)
        (TensorProduct.piScalarRight K L L m))

/-- The literal evaluation square commutes with scalar extension. -/
theorem coefficientEvaluation_baseChange_commute
    (ρ : Representation K G (m → K)) (σ : Representation K G (n → K))
    (t : L ⊗[K] (Representation.IntertwiningMap ρ σ ⊗[K] (m → K))) :
    TensorProduct.piScalarRight K L L n ((coefficientEvaluation ρ σ).baseChange L t) =
      coefficientEvaluation (coordinateScalarExtension (algebraMap K L) ρ)
        (coordinateScalarExtension (algebraMap K L) σ)
        (evaluationSourceBaseChangeEquiv (L := L) ρ σ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a t =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul f v =>
          simp [evaluationSourceBaseChangeEquiv, LinearEquiv.trans_apply,
            TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
            explicitHomScalarExtensionEquiv_tmul_apply, Algebra.smul_def, mul_comm]
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

end Coordinates

section Reflection

variable {K L V W : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- A field extension reflects bijectivity of a finite-dimensional linear map. -/
theorem bijective_of_baseChange_bijective (f : V →ₗ[K] W)
    (h : Function.Bijective (f.baseChange L)) : Function.Bijective f := by
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Module.Flat.tensorProduct_mk_injective (R := K) (M := V) (S := L)
    apply h.injective
    change TensorProduct.tmul K (1 : L) (f x) = TensorProduct.tmul K (1 : L) (f y)
    rw [hxy]
  have hdim : Module.finrank K V = Module.finrank K W := by
    simpa only [Module.finrank_baseChange] using
      (LinearEquiv.ofBijective (f.baseChange L) h).finrank_eq
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

end Reflection

section Descent

variable {K L G m n : Type*} [Field K] [Field L] [Algebra K L]
  [Monoid G] [Fintype G] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

set_option backward.isDefEq.respectTransparency false in
/-- The commuting square transfers bijective evaluation back to its given
coefficient field. The Clifford specialization supplies this premise. -/
theorem coefficientEvaluation_bijective_of_scalarExtension
    (ρ : Representation K G (m → K)) (σ : Representation K G (n → K))
    (h : Function.Bijective (coefficientEvaluation
      (coordinateScalarExtension (algebraMap K L) ρ)
      (coordinateScalarExtension (algebraMap K L) σ))) :
    Function.Bijective (coefficientEvaluation ρ σ) := by
  refine bijective_of_baseChange_bijective (K := K) (L := L)
    (V := Representation.IntertwiningMap ρ σ ⊗[K] (m → K)) (W := n → K)
    (coefficientEvaluation ρ σ) ?_
  have heq : (coefficientEvaluation ρ σ).baseChange L =
      (TensorProduct.piScalarRight K L L n).symm.toLinearMap.comp
        ((coefficientEvaluation (coordinateScalarExtension (algebraMap K L) ρ)
          (coordinateScalarExtension (algebraMap K L) σ)).comp
          (evaluationSourceBaseChangeEquiv (L := L) ρ σ).toLinearMap) := by
    apply LinearMap.ext
    intro t
    apply (TensorProduct.piScalarRight K L L n).injective
    simpa using coefficientEvaluation_baseChange_commute (L := L) ρ σ t
  rw [heq]
  exact (TensorProduct.piScalarRight K L L n).symm.bijective.comp
    (h.comp (evaluationSourceBaseChangeEquiv (L := L) ρ σ).bijective)

end Descent

end Feit
