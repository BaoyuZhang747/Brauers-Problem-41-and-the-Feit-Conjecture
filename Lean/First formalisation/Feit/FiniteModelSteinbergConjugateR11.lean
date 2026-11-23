import Feit.FiniteModelSteinbergR11
import Mathlib.CategoryTheory.Conj

/-! An actual automorphism of the same group scheme transports the
finite-model certificate. The geometric group and Frobenius model stay
unchanged; only the model identification is composed with that automorphism.
No Lang or finite-fixed statement is assumed here. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.FiniteModelSteinbergConjugateR11
open FiniteModelSteinbergR11

variable (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
  (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)

/-- Conjugating the actual endomorphism preserves its finite-model Domain. -/
theorem domain_conjugate (h : Domain F L G sigma) (u : G ≅ G) :
    Domain F L G (u.conj sigma) := by
  rcases h with ⟨hft, hqc, hsep, hred, hconn, G0, f0, e,
    hft0, hqc0, hsep0, hfrob, m, d, hm, hd, hpower⟩
  refine ⟨hft, hqc, hsep, hred, hconn, G0, f0, e ≪≫ u,
    hft0, hqc0, hsep0, hfrob, m, d, hm, hd, ?_⟩
  let B := (Over.pullback (Spec.map
    (CommRingCat.ofHom (algebraMap F L)))).mapGrp
  have hc : sigma ^ m = e.conj (B.map (f0 ^ d)) := hpower
  change (u.conj sigma) ^ m = (e ≪≫ u).conj (B.map (f0 ^ d))
  rw [← Iso.conj_pow, Iso.trans_conj, ← hc]

end Feit.FiniteModelSteinbergConjugateR11
