import Feit.FiniteModelSteinbergGeneralR11
import Feit.FiniteModelLangWitnessR11

/-! WORK ONLY: conditional specialization of the proposed general-field
background statements to the SAME positive iterate. The already proved
subgroup equality and same-model power certificate require no algebraicity
of the ambient field. No input or witness is postulated by this module. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.FiniteModelLangGeneralWitnessR11
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open FiniteModelSteinbergGeneralR11

variable (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
  [IsAlgClosed L]
  (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)

/-- The same actual fixed subgroup is finite under the explicit input. -/
theorem fixed_finite (hFinite : FiniteFixedStatement)
    (hDomain : FiniteModelSteinbergR11.Domain F L G sigma)
    (r : ℕ) (hr : 0 < r) :
    Finite (EndomorphismFixedPeriodR11.fixed (pointEnd L sigma) r) := by
  rw [FiniteModelLangWitnessR11.fixed_eq L G sigma r]
  exact hFinite F L G (sigma ^ r)
    (FiniteModelSteinbergPowerR11.domain_power F L G sigma hDomain r hr)

/-- The witness has exactly the inverse of the prescribed target n. -/
theorem exists_lang_witness (hLang : LangStatement)
    (hDomain : FiniteModelSteinbergR11.Domain F L G sigma)
    (r : ℕ) (hr : 0 < r) (n : base L ⟶ G.X) :
    ∃ a : base L ⟶ G.X, a⁻¹ * (pointEnd L sigma)^[r] a = n⁻¹ := by
  obtain ⟨a, ha⟩ := hLang F L G (sigma ^ r)
    (FiniteModelSteinbergPowerR11.domain_power F L G sigma hDomain r hr) n⁻¹
  refine ⟨a, ?_⟩
  rw [GroupSchemePointEndPowerR11.iterate_apply]
  exact ha

end Feit.FiniteModelLangGeneralWitnessR11
