import Feit.RegularTraceSemisimplicityR27
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.TensorProduct.Finite

/-! The SAME regular trace form stays nondegenerate under a field extension.
Over an algebraically closed extension, its derived semisimplicity then gives
an actual matrix-product equivalence. No split equivalence is supplied. -/
noncomputable section
open scoped TensorProduct
namespace Feit.RegularTraceAlgebraicClosureSplitR27
open RegularTraceSpecializationR27 RegularTraceSemisimplicityR27

variable (K A L : Type*) [Field K] [Ring A] [Algebra K A]
  [Module.Finite K A] [Field L] [Algebra K L]

theorem nondegenerate_fieldExtension
    (h : (regularTraceForm K A).Nondegenerate) :
    (regularTraceForm L (L ⊗[K] A)).Nondegenerate := by
  classical
  let b := Module.Free.chooseBasis K A
  have hdet := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp h
  apply (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero
    (Algebra.TensorProduct.basis L b)).mpr
  rw [regularTraceForm_gram_baseChange K A L b, ← RingHom.map_det]
  intro hzero
  apply hdet
  apply (algebraMap K L).injective
  simpa only [map_zero] using hzero

theorem exists_matrix_product_of_isAlgClosed [IsAlgClosed L]
    (h : (regularTraceForm K A).Nondegenerate) :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty ((L ⊗[K] A) ≃ₐ[L] Π i, Matrix (Fin (d i)) (Fin (d i)) L) := by
  letI : IsSemisimpleRing (L ⊗[K] A) :=
    isSemisimple_of_regularTraceForm L (L ⊗[K] A)
      (nondegenerate_fieldExtension K A L h)
  exact IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed L (L ⊗[K] A)

end Feit.RegularTraceAlgebraicClosureSplitR27
