import Feit.FiniteModelSteinbergR11
import Feit.FunctorConjugatePowerR11

/-! WORK ONLY: positive powers retain the SAME actual finite-field model.
No Lang surjectivity or finite-fixed assertion is assumed or proved here. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.FiniteModelSteinbergPowerR11
open FiniteModelSteinbergR11

variable (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
  (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)

/-- Keep G0, f0 and e; only the positive model exponent changes to d*r. -/
theorem domain_power (h : Domain F L G sigma) (r : ℕ) (hr : 0 < r) :
    Domain F L G (sigma ^ r) := by
  rcases h with ⟨hft, hqc, hsep, hred, hconn, G0, f0, e,
    hft0, hqc0, hsep0, hfrob, m, d, hm, hd, hpower⟩
  refine ⟨hft, hqc, hsep, hred, hconn, G0, f0, e,
    hft0, hqc0, hsep0, hfrob, m, d * r, hm, Nat.mul_pos hd hr, ?_⟩
  exact FunctorConjugatePowerR11.power_certificate
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).mapGrp
    e sigma f0 m d r hpower

end Feit.FiniteModelSteinbergPowerR11
