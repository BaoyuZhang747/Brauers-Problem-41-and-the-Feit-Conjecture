import Feit.LangNormCarrier
import Feit.FiniteModelSteinbergPowerR11
import Feit.GroupSchemePointEndPowerR11

/-! The ordered norm calculation in exceptional_common.tex:82–85 for the
actual point endomorphism. No inverse endomorphism or norm-solvability
premise is supplied. The universal Lang statement remains explicit. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.FiniteModelLangNormR11
open LangNormCarrier AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open FiniteModelSteinbergR11

section Group
variable {X : Type*} [Group X]

/-- The ordered norm of a Lang element telescopes, for any endomorphism. -/
theorem norm_lang (f : X →* X) (r : ℕ) (a : X) :
    twistedProduct f (a⁻¹ * f a) r = a⁻¹ * f^[r] a := by
  simpa only [lift, map_inv, inv_inv, iterate_map_inv] using
    twistedProduct_lift f a⁻¹ r

/-- Lang surjectivity for the iterate supplies every ordered norm value. -/
theorem norm_surjective (f : X →* X) (r : ℕ)
    (hLang : Function.Surjective (fun a : X => a⁻¹ * f^[r] a)) :
    Function.Surjective (fun x : X => twistedProduct f x r) := by
  intro x
  obtain ⟨a, ha⟩ := hLang x
  exact ⟨a⁻¹ * f a, (norm_lang f r a).trans ha⟩

end Group

variable (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
  [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)

/-- The SAME finite-model certificate gives the displayed norm conclusion
on actual L-points, for every positive iterate of sigma. -/
theorem norm_surjective_of_domain (hLang : LangStatement)
    (hDomain : Domain F L G sigma) (r : ℕ) (hr : 0 < r) :
    Function.Surjective (fun x : base L ⟶ G.X =>
      twistedProduct (pointEnd L sigma) x r) := by
  apply norm_surjective (pointEnd L sigma) r
  intro x
  obtain ⟨a, ha⟩ := hLang F L G (sigma ^ r)
    (FiniteModelSteinbergPowerR11.domain_power F L G sigma hDomain r hr) x
  refine ⟨a, ?_⟩
  change a⁻¹ * (pointEnd L sigma)^[r] a = x
  rw [GroupSchemePointEndPowerR11.iterate_apply]
  exact ha

end Feit.FiniteModelLangNormR11
