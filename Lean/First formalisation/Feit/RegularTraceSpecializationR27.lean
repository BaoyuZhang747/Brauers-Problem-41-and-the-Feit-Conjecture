import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Free

/-! Regular trace for a possibly noncommutative finite free algebra. The same
trace form is compared in its specialization and fraction-field scalar extension.
Nondegeneracy of the specialized form is an input to the generic bridge; an
application must prove it for its actual specialized algebra. -/
noncomputable section
open scoped TensorProduct
namespace Feit.RegularTraceSpecializationR27
open Module LinearMap

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]

def regularTrace : A →ₗ[R] R :=
  (LinearMap.trace R A).comp (Algebra.lmul R A).toLinearMap

def regularTraceForm : LinearMap.BilinForm R A :=
  LinearMap.compr₂ (Algebra.lmul R A).toLinearMap (regularTrace R A)

@[simp]
theorem regularTrace_apply (a : A) :
    regularTrace R A a = LinearMap.trace R A (Algebra.lmul R A a) := rfl

@[simp]
theorem regularTraceForm_apply (a b : A) :
    regularTraceForm R A a b =
      LinearMap.trace R A (Algebra.lmul R A (a * b)) := rfl

theorem regularTrace_algEquiv {B : Type*} [Ring B] [Algebra R B]
    (e : A ≃ₐ[R] B) (a : A) :
    regularTrace R B (e a) = regularTrace R A a := by
  have hmul : e.toLinearEquiv.conj (Algebra.lmul R A a) =
      Algebra.lmul R B (e a) := by
    apply LinearMap.ext
    intro b
    change e (a * e.symm b) = e a * b
    rw [map_mul, e.apply_symm_apply]
  change LinearMap.trace R B (Algebra.lmul R B (e a)) =
    LinearMap.trace R A (Algebra.lmul R A a)
  rw [← hmul]
  exact LinearMap.trace_conj' _ _

theorem regularTraceForm_algEquiv {B : Type*} [Ring B] [Algebra R B]
    (e : A ≃ₐ[R] B) (a b : A) :
    regularTraceForm R B (e a) (e b) = regularTraceForm R A a b := by
  change regularTrace R B (e a * e b) = regularTrace R A (a * b)
  rw [← map_mul]
  exact regularTrace_algEquiv R A e (a * b)

section FiniteFree
variable [Module.Free R A] [Module.Finite R A]

theorem regularTrace_one_tmul (S : Type*) [CommRing S] [Algebra R S] (a : A) :
    regularTrace S (S ⊗[R] A) (1 ⊗ₜ[R] a) =
      algebraMap R S (regularTrace R A a) := by
  change LinearMap.trace S (S ⊗[R] A)
      (Algebra.lmul S (S ⊗[R] A) (1 ⊗ₜ[R] a)) =
    algebraMap R S (LinearMap.trace R A (Algebra.lmul R A a))
  rw [← Algebra.baseChange_lmul]
  exact LinearMap.trace_baseChange _ S

theorem regularTraceForm_one_tmul (S : Type*) [CommRing S] [Algebra R S]
    (a b : A) :
    regularTraceForm S (S ⊗[R] A) (1 ⊗ₜ[R] a) (1 ⊗ₜ[R] b) =
      algebraMap R S (regularTraceForm R A a b) := by
  change regularTrace S (S ⊗[R] A) ((1 ⊗ₜ[R] a) * (1 ⊗ₜ[R] b)) =
    algebraMap R S (regularTrace R A (a * b))
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  exact regularTrace_one_tmul R A S (a * b)

theorem regularTraceForm_gram_baseChange (S : Type*) [CommRing S] [Algebra R S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι R A) :
    LinearMap.BilinForm.toMatrix (Algebra.TensorProduct.basis S b)
        (regularTraceForm S (S ⊗[R] A)) =
      (algebraMap R S).mapMatrix (LinearMap.BilinForm.toMatrix b (regularTraceForm R A)) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply,
    LinearMap.BilinForm.toMatrix_apply, Algebra.TensorProduct.basis_apply]
  exact regularTraceForm_one_tmul R A S (b i) (b j)

/-- A nondegenerate specialization forces the same regular trace form to be
nondegenerate over the fraction field. Evaluation itself need not be injective. -/
theorem nondegenerate_fraction_of_specialization [IsDomain R]
    (S K : Type*) [Field S] [Field K] [Algebra R S] [Algebra R K]
    [IsFractionRing R K]
    (hspecial : (regularTraceForm S (S ⊗[R] A)).Nondegenerate) :
    (regularTraceForm K (K ⊗[R] A)).Nondegenerate := by
  classical
  let b := Module.Free.chooseBasis R A
  let gram := LinearMap.BilinForm.toMatrix b (regularTraceForm R A)
  have hSdet : algebraMap R S gram.det ≠ 0 := by
    have h := (BilinForm.nondegenerate_iff_det_ne_zero
      (Algebra.TensorProduct.basis S b)).mp hspecial
    rw [regularTraceForm_gram_baseChange R A S b, ← RingHom.map_det] at h
    exact h
  have hdet : gram.det ≠ 0 := by
    intro h
    apply hSdet
    rw [h, map_zero]
  have hKdet : algebraMap R K gram.det ≠ 0 := by
    intro h
    apply hdet
    apply IsFractionRing.injective R K
    simpa only [map_zero] using h
  apply (BilinForm.nondegenerate_iff_det_ne_zero
    (Algebra.TensorProduct.basis K b)).mpr
  rw [regularTraceForm_gram_baseChange R A K b, ← RingHom.map_det]
  exact hKdet

end FiniteFree
end Feit.RegularTraceSpecializationR27
