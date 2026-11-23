import Feit.MatrixFrobeniusCayleyR2
import Feit.QuadraticFiniteFieldTraceOneR2
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The literal q-power Cayley covariance with the actual trace-one
coefficient from a quadratic finite-field extension. The coefficient is
embedded into an ambient field, or into the constructed algebraic closure.
Only embedded quadratic-field elements are proved fixed by q-squared power. -/

noncomputable section
namespace Feit.FiniteFieldFrobeniusCayleyR2
open AllCharacteristicCayleyR2

variable (F L : Type*) [Field F] [Finite F] [Field L] [Algebra F L]

/-- The genuine q-power ring endomorphism of the ambient field. -/
def qFrobenius : L →+* L := by
  let : Fintype F := Fintype.ofFinite F
  exact (FiniteField.frobeniusAlgHom F L).toRingHom

@[simp] theorem qFrobenius_apply (x : L) : qFrobenius F L x = x ^ Nat.card F := by
  let : Fintype F := Fintype.ofFinite F
  simp only [qFrobenius, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card]

variable (K : Type*) [Field K] [Algebra F K] (hquad : Module.finrank F K = 2)
    (e : K →ₐ[F] L)

/-- The source coefficient, using the actual chosen trace-one element. -/
def embeddedDelta : L := e (QuadraticFiniteFieldTraceOneR2.delta F K hquad)

theorem embeddedDelta_add_pow :
    embeddedDelta F L K hquad e + (embeddedDelta F L K hquad e) ^ Nat.card F = 1 := by
  have he := congrArg e (QuadraticFiniteFieldTraceOneR2.delta_add_pow_card F K hquad)
  simpa only [map_add, map_pow, map_one, embeddedDelta] using he

theorem embeddedDelta_add_frobenius :
    embeddedDelta F L K hquad e + qFrobenius F L (embeddedDelta F L K hquad e) = 1 := by
  rw [qFrobenius_apply]
  exact embeddedDelta_add_pow F L K hquad e

include hquad in
/-- The square of ambient Frobenius fixes the embedded quadratic field,
without an assertion about arbitrary ambient-field elements. -/
theorem frobenius_twice_embedded (x : K) :
    qFrobenius F L (qFrobenius F L (e x)) = e x := by
  rw [qFrobenius_apply, qFrobenius_apply, ← map_pow, ← map_pow,
    QuadraticFiniteFieldTraceOneR2.pow_card_twice F K hquad]

theorem embeddedDelta_frobenius_twice :
    qFrobenius F L (qFrobenius F L (embeddedDelta F L K hquad e)) =
      embeddedDelta F L K hquad e :=
  frobenius_twice_embedded F L K hquad e _

section Matrices
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Entrywise q-power followed by actual matrix transpose. -/
def qTranspose (u : Matrix n n L) : Matrix n n L :=
  MatrixFrobeniusCayleyR2.antiTranspose (qFrobenius F L) u

@[simp] theorem qTranspose_apply (u : Matrix n n L) (i j : n) :
    qTranspose F L u i j = (u j i) ^ Nat.card F := qFrobenius_apply F L (u j i)

/-- Actual algebraic unitary Frobenius on unipotent matrices. -/
def groupFrobenius (u : Matrix n n L) : Matrix n n L :=
  Ring.inverse (qTranspose F L u)

/-- Actual q-semilinear Lie Frobenius. -/
def lieFrobenius (x : Matrix n n L) : Matrix n n L := -qTranspose F L x

def sourceCayley (u : Matrix n n L) : Matrix n n L :=
  cayley (embeddedDelta F L K hquad e) ((embeddedDelta F L K hquad e) ^ Nat.card F) u

def sourceUncayley (x : Matrix n n L) : Matrix n n L :=
  uncayley (embeddedDelta F L K hquad e) ((embeddedDelta F L K hquad e) ^ Nat.card F) x

theorem groupFrobenius_unipotent (u : Matrix n n L) (hu : IsNilpotent (u - 1)) :
    IsNilpotent (groupFrobenius F L u - 1) :=
  MatrixFrobeniusCayleyR2.groupFrobenius_unipotent (qFrobenius F L) u hu

theorem lieFrobenius_nilpotent (x : Matrix n n L) (hx : IsNilpotent x) :
    IsNilpotent (lieFrobenius F L x) :=
  MatrixFrobeniusCayleyR2.lieFrobenius_nilpotent (qFrobenius F L) x hx

/-- Literal source covariance with the constructed and embedded delta. -/
theorem sourceCayley_frobenius (u : Matrix n n L) (hu : IsNilpotent (u - 1)) :
    sourceCayley F L K hquad e (groupFrobenius F L u) =
      lieFrobenius F L (sourceCayley F L K hquad e u) := by
  simpa only [sourceCayley, groupFrobenius, lieFrobenius, qTranspose,
    MatrixFrobeniusCayleyR2.groupFrobenius, MatrixFrobeniusCayleyR2.lieFrobenius,
    qFrobenius_apply] using
      MatrixFrobeniusCayleyR2.cayley_frobenius (qFrobenius F L)
        (embeddedDelta F L K hquad e) (embeddedDelta_add_frobenius F L K hquad e)
        (embeddedDelta_frobenius_twice F L K hquad e) u hu

theorem sourceUncayley_frobenius (x : Matrix n n L) (hx : IsNilpotent x) :
    groupFrobenius F L (sourceUncayley F L K hquad e x) =
      sourceUncayley F L K hquad e (lieFrobenius F L x) := by
  simpa only [sourceUncayley, groupFrobenius, lieFrobenius, qTranspose,
    MatrixFrobeniusCayleyR2.groupFrobenius, MatrixFrobeniusCayleyR2.lieFrobenius,
    qFrobenius_apply] using
      MatrixFrobeniusCayleyR2.uncayley_frobenius (qFrobenius F L)
        (embeddedDelta F L K hquad e) (embeddedDelta_add_frobenius F L K hquad e)
        (embeddedDelta_frobenius_twice F L K hquad e) x hx

end Matrices

section AlgebraicClosure
/-- An actual embedding of the quadratic field into the algebraic closure,
constructed from its proved finite dimensionality. -/
def closureEmbedding : K →ₐ[F] AlgebraicClosure F := by
  let : FiniteDimensional F K := QuadraticFiniteFieldTraceOneR2.finiteDimensional F K hquad
  exact IsAlgClosed.lift

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The source algebraic-closure matrix identity has no supplied embedding,
trace-one coefficient, or coefficient-periodicity premise. -/
theorem algebraicClosure_cayley_frobenius (u : Matrix n n (AlgebraicClosure F))
    (hu : IsNilpotent (u - 1)) :
    sourceCayley F (AlgebraicClosure F) K hquad (closureEmbedding F K hquad)
        (groupFrobenius F (AlgebraicClosure F) u) =
      lieFrobenius F (AlgebraicClosure F)
        (sourceCayley F (AlgebraicClosure F) K hquad (closureEmbedding F K hquad) u) :=
  sourceCayley_frobenius F (AlgebraicClosure F) K hquad (closureEmbedding F K hquad) u hu

theorem algebraicClosure_uncayley_frobenius (x : Matrix n n (AlgebraicClosure F))
    (hx : IsNilpotent x) :
    groupFrobenius F (AlgebraicClosure F)
        (sourceUncayley F (AlgebraicClosure F) K hquad (closureEmbedding F K hquad) x) =
      sourceUncayley F (AlgebraicClosure F) K hquad (closureEmbedding F K hquad)
        (lieFrobenius F (AlgebraicClosure F) x) :=
  sourceUncayley_frobenius F (AlgebraicClosure F) K hquad (closureEmbedding F K hquad) x hx

end AlgebraicClosure
end Feit.FiniteFieldFrobeniusCayleyR2
