import Feit.FiniteModelLangNormR11
import Feit.FiniteModelLangGeneralWitnessR11

/-! The displayed ordered norm consequence on actual field points over an
arbitrary algebraically closed extension of the finite model field.
The general Lang statement remains explicit; the earlier algebraicity-
restricted module is unchanged. No exceptional-group recognition is made. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.FiniteModelLangGeneralNormR11
open LangNormCarrier AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

variable (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
  [IsAlgClosed L]
  (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)

/-- Every point is an ordered norm for each positive iterate of the SAME
finite-model endomorphism, under the explicit general Lang statement. -/
theorem norm_surjective_of_domain
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hDomain : FiniteModelSteinbergR11.Domain F L G sigma)
    (r : ℕ) (hr : 0 < r) :
    Function.Surjective (fun x : base L ⟶ G.X =>
      twistedProduct (pointEnd L sigma) x r) := by
  intro x
  obtain ⟨a, ha⟩ := FiniteModelLangGeneralWitnessR11.exists_lang_witness
    F L G sigma hLang hDomain r hr x⁻¹
  refine ⟨a⁻¹ * pointEnd L sigma a, ?_⟩
  exact (FiniteModelLangNormR11.norm_lang (pointEnd L sigma) r a).trans
    (by simpa only [inv_inv] using ha)

end Feit.FiniteModelLangGeneralNormR11
