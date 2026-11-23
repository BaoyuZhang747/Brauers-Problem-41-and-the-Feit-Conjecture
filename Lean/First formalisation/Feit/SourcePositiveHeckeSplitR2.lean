import Feit.SourcePositiveHeckeSemisimpleR2
import Feit.HeckeAbsoluteSimpleInputR2
import Feit.SplitSemisimpleOfScalarEndR2
import Feit.AbsoluteSimpleScalarEndR2

/-! Actual rational matrix-product decompositions of the source Hecke
algebras at positive parameters. Semisimplicity has been derived through the
faithful positive regular module. The explicit DJM absolute-simplicity
corollary applies to each actual simple left ideal; scalar-extension Schur
descends its endomorphisms to rational scalars. The genuine Wedderburn
decomposition then becomes a product of full rational matrix algebras.
No decomposition, scalar-endomorphism, semisimplicity or selected-module
conclusion is an input to the type A/B endpoints.
-/

noncomputable section
open scoped TensorProduct
namespace Feit.SourcePositiveHeckeSplitR2
open CoxeterHeckePresentationR2 HeckeCoxeterBasisInputR2 HeckeAbsoluteSimpleInputR2
open AlgebraModuleScalarExtensionR2

theorem exists_matrix_product_of_absolute_simple (k A : Type*)
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] [IsSemisimpleRing A]
    (habs : ∀ (I : Ideal A), IsSimpleModule A I → SimpleAfterAlgebraicClosure k A I) :
    ∃ (m : ℕ) (d : Fin m → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (A ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k) := by
  apply SplitSemisimpleOfScalarEndR2.exists_matrix_product_of_scalar_end k A
  intro I hI
  let : IsSimpleModule A I := hI
  let : FiniteDimensional k I :=
    Module.Finite.of_injective (I.subtype.restrictScalars k) Subtype.val_injective
  let := extensionModule k (AlgebraicClosure k) A I
  let : IsSimpleModule (AlgebraicClosure k ⊗[k] A) (AlgebraicClosure k ⊗[k] I) := habs I hI
  exact scalarEnd_surjective_of_extension_simple k (AlgebraicClosure k) A I

theorem typeA_split (hBasis : TypeABasisInput.{0})
    (hAbsolute : TypeAAbsoluteSimpleInput.{0,0})
    (n : ℕ) (hn : 1 ≤ n) (q : ℚ) (hq : 0 < q) :
    ∃ (m : ℕ) (d : Fin m → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (TypeA ℚ n q ≃ₐ[ℚ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℚ) := by
  classical
  have hu : IsUnit q := isUnit_iff_ne_zero.mpr (ne_of_gt hq)
  let B := typeABasis hBasis ℚ n hn q hu
  let : Finite (CoxeterMatrix.A (n - 1)).Group := typeA_finite hBasis ℚ n hn q hu
  let : Module.Finite ℚ (TypeA ℚ n q) := Module.Finite.of_basis B.basis
  let : IsSemisimpleRing (TypeA ℚ n q) :=
    SourcePositiveHeckeSemisimpleR2.typeA_isSemisimple hBasis n hn q hq
  apply exists_matrix_product_of_absolute_simple ℚ (TypeA ℚ n q)
  intro I hI
  let : IsSimpleModule (TypeA ℚ n q) I := hI
  let : FiniteDimensional ℚ I :=
    Module.Finite.of_injective (I.subtype.restrictScalars ℚ) Subtype.val_injective
  exact hAbsolute ℚ n hn q hu I

theorem typeB_split (hBasis : TypeBBasisInput.{0})
    (hAbsolute : TypeBAbsoluteSimpleInput.{0,0})
    (n : ℕ) (hn : 1 ≤ n) (q Q : ℚ) (hq : 0 < q) (hQ : 0 < Q) :
    ∃ (m : ℕ) (d : Fin m → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (TypeB ℚ n q Q ≃ₐ[ℚ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℚ) := by
  classical
  have hu : IsUnit q := isUnit_iff_ne_zero.mpr (ne_of_gt hq)
  have hU : IsUnit Q := isUnit_iff_ne_zero.mpr (ne_of_gt hQ)
  let B := typeBBasis hBasis ℚ n hn q Q hu hU
  let : Finite (sourceBMatrix n).Group := typeB_finite hBasis ℚ n hn q Q hu hU
  let : Module.Finite ℚ (TypeB ℚ n q Q) := Module.Finite.of_basis B.basis
  let : IsSemisimpleRing (TypeB ℚ n q Q) :=
    SourcePositiveHeckeSemisimpleR2.typeB_isSemisimple hBasis n hn q Q hq hQ
  apply exists_matrix_product_of_absolute_simple ℚ (TypeB ℚ n q Q)
  intro I hI
  let : IsSimpleModule (TypeB ℚ n q Q) I := hI
  let : FiniteDimensional ℚ I :=
    Module.Finite.of_injective (I.subtype.restrictScalars ℚ) Subtype.val_injective
  exact hAbsolute ℚ n hn q Q hu I

end Feit.SourcePositiveHeckeSplitR2

