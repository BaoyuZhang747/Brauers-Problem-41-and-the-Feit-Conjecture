import Feit.TypeAProductNativeMatrixR9
import Feit.ClassicalBlockRationalDLInterfaceR7

/-! The native product points have literal diagonal representatives, hence
satisfy the existing algebraically closed matrix semisimplicity predicate.
This does not assert membership in an old rationalDual carrier or identify
an old published dual character. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProductNativeSemisimpleR9
open Matrix ClassicalBlockRationalDLInterfaceR7
open TypeADiagonalTorusRepresentationR8 TypeAProjectiveDiagonalEmbeddingR8
open TypeAProductNativeMatrixR9 TypeAProductLatticePointsR9
open CycleFactorReversalR9 TypeAProjectiveDualWordR9
variable (F L : Type) [Field F] [Finite F] [Field L]
variable [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
variable (D : BlockDatum F L)

theorem embedding_semisimple (t : ProjectiveDiagonal (Fin D.n) Lˣ) :
    semisimple F L D (embedding (Fin D.n) L t) := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (commonScalar (Fin D.n) Lˣ).range t
  rw [embedding_mk]
  refine ⟨1,u,?_⟩
  simp

variable (J : Type*) [Fintype J] [DecidableEq J]
variable (v : Equiv.Perm J) (e : J→Equiv.Perm (Fin D.n))
variable (p : ℕ) [Fact p.Prime] [CharP L p]
variable (k : ℕ) (hk : 0<k) (b : Bool) (psi : SourceFiniteFieldConventionR5.Convention L p)

theorem matrixPoint_semisimple (i₀ : Fin D.n)
    (x : Cokernel J (Fin D.n) v e p k b) (j : J) :
    semisimple F L D (matrixPoint J (Fin D.n) v e p k hk b L psi i₀ x j) :=
  embedding_semisimple F L D (point J (Fin D.n) v e p k hk b L psi i₀ x j)

theorem returnPoint_semisimple (r : ℕ) (a : Index r→Equiv.Perm (Fin D.n))
    (i₀ : Fin D.n) (x : Cokernel (Index r) (Fin D.n) (successor r) a p k b) :
    semisimple F L D (returnPoint (Fin D.n) p k hk b L psi r a i₀ x).val :=
  matrixPoint_semisimple F L D (Index r) (successor r) a p k hk b psi i₀ x 0

end Feit.TypeAProductNativeSemisimpleR9
