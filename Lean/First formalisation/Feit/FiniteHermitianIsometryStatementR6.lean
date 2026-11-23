import Feit.HermitianIsometryGroupEquivR3
import Feit.QuadraticFiniteFieldTraceOneR2

/-! Proposed universal finite quadratic-field Hermitian classification,
Grove (2002), Theorem 10.3 p87, with definitions and matrix convention on
pp85-86 and Corollary10.4 p88. This is a closed Prop, not an inhabitant.
It is not used as an input before separate source/type review and root
registration. No particular trace form, torus, character or Feit claim
occurs in the proposed statement.

Grove uses a form linear in its first argument, with Gram change
T.transpose * H * sigma(T). The project conjugates the first argument.
The elementary conjugation identity below supplies the exact conversion
by applying Grove's convention to sigma(H). Characteristic two is allowed.
-/

noncomputable section
namespace Feit.FiniteHermitianIsometryStatementR6
open QuadraticFiniteFieldTraceOneR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2)

/-- Universal old classification statement, proposed and uninhabited here.
Invertibility is the actual matrix unit structure, not a supplied name
for nondegeneracy. All dimensions, including zero, are quantified. -/
def Statement : Prop :=
  ∀ (n : ℕ) (H : (Matrix (Fin n) (Fin n) K)ˣ),
    (H.val.map (sigma F K hquad)).transpose=H.val →
      ∃ T : (Matrix (Fin n) (Fin n) K)ˣ,
        (T.val.map (sigma F K hquad)).transpose * H.val * T.val=1

theorem matrix_conjugation_twice {I J : Type*} (A : Matrix I J K) :
    (A.map (sigma F K hquad)).map (sigma F K hquad)=A := by
  ext i j
  exact sigma_involutive F K hquad (A i j)

theorem grove_gram_iff (n : ℕ) (H T : (Matrix (Fin n) (Fin n) K)ˣ) :
    T.val.transpose * H.val.map (sigma F K hquad) * T.val.map (sigma F K hquad)=1 ↔
      (T.val.map (sigma F K hquad)).transpose * H.val * T.val=1 := by
  have ht (A : Matrix (Fin n) (Fin n) K) :
      A.transpose.map (sigma F K hquad)=(A.map (sigma F K hquad)).transpose := rfl
  have ho : (1 : Matrix (Fin n) (Fin n) K).map (sigma F K hquad)=1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  constructor
  · intro h
    have hh := congrArg (fun A : Matrix (Fin n) (Fin n) K => A.map (sigma F K hquad)) h
    simpa only [Matrix.map_mul,ht,matrix_conjugation_twice,ho] using hh
  · intro h
    have hh := congrArg (fun A : Matrix (Fin n) (Fin n) K => A.map (sigma F K hquad)) h
    simpa only [Matrix.map_mul,ht,matrix_conjugation_twice,ho] using hh

theorem conjugate_hermitian (n : ℕ) (H : (Matrix (Fin n) (Fin n) K)ˣ)
    (hH : (H.val.map (sigma F K hquad)).transpose=H.val) :
    ((H.val.map (sigma F K hquad)).map (sigma F K hquad)).transpose=
      H.val.map (sigma F K hquad) := by
  have hh := congrArg (fun A : Matrix (Fin n) (Fin n) K => A.map (sigma F K hquad)) hH
  exact hh

/-- The empty dimension is already proved independently of the proposal. -/
theorem zero_dimension (H : (Matrix (Fin 0) (Fin 0) K)ˣ) :
    ∃ T : (Matrix (Fin 0) (Fin 0) K)ˣ,
      (T.val.map (sigma F K hquad)).transpose * H.val * T.val=1 := by
  refine ⟨1,?_⟩
  ext i
  exact Fin.elim0 i

end Feit.FiniteHermitianIsometryStatementR6
