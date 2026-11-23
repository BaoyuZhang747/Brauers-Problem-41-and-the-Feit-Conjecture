import Feit.FiniteModelSteinbergR11

/-! An actual positive scheme root retains the SAME finite-field model,
Frobenius and comparison isomorphism. No point-surjectivity or Lang
hypothesis is used; only the positive return exponent changes. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.FiniteModelSteinbergRootR12
open FiniteModelSteinbergR11

variable (K k : Type) [Field K] [Fintype K] [Field k] [Algebra K k]
  (G : Grp (Over (Spec (CommRingCat.of k))))

theorem domain_root (sigma F : End G) (m : ℕ) (hm : 0 < m)
    (hroot : sigma ^ m = F) (h : Domain K k G F) : Domain K k G sigma := by
  rcases h with ⟨hft, hqc, hsep, hred, hconn, G0, f0, e,
    hft0, hqc0, hsep0, hfrob, n, d, hn, hd, hpower⟩
  refine ⟨hft, hqc, hsep, hred, hconn, G0, f0, e,
    hft0, hqc0, hsep0, hfrob, m * n, d, Nat.mul_pos hm hn, hd, ?_⟩
  rw [pow_mul, hroot]
  exact hpower

end Feit.FiniteModelSteinbergRootR12
