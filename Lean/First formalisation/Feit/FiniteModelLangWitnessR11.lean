import Feit.FiniteModelSteinbergPowerR11
import Feit.GroupSchemePointEndPowerR11
import Feit.EndomorphismFixedPeriodR11

/-! WORK ONLY: specialize the two explicit universal background statements
to the SAME positive iterate and literal point group. No input is inhabited. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.FiniteModelLangWitnessR11
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open FiniteModelSteinbergR11

variable (L : Type) [Field L]
  (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)

/-- The two literal fixed subgroups agree, on the same point carrier. -/
theorem fixed_eq (r : ℕ) :
    EndomorphismFixedPeriodR11.fixed (pointEnd L sigma) r =
      fixedPoints L (sigma ^ r) := by
  apply Subgroup.ext
  intro x
  change ((pointEnd L sigma)^[r] x = x) ↔ (pointEnd L (sigma ^ r) x = x)
  rw [GroupSchemePointEndPowerR11.iterate_apply]
  rfl

variable (F : Type) [Field F] [Fintype F] [Algebra F L]
  [Algebra.IsAlgebraic F L] [IsAlgClosed L]

/-- Finiteness comes only from the separately stated finite-fixed theorem. -/
theorem fixed_finite (hFinite : FiniteFixedStatement)
    (hDomain : Domain F L G sigma) (r : ℕ) (hr : 0 < r) :
    Finite (EndomorphismFixedPeriodR11.fixed (pointEnd L sigma) r) := by
  rw [fixed_eq L G sigma r]
  exact hFinite F L G (sigma ^ r)
    (FiniteModelSteinbergPowerR11.domain_power F L G sigma hDomain r hr)

/-- Lang supplies the witness with exactly n inverse as the target. -/
theorem exists_lang_witness (hLang : LangStatement)
    (hDomain : Domain F L G sigma) (r : ℕ) (hr : 0 < r)
    (n : base L ⟶ G.X) :
    ∃ a : base L ⟶ G.X, a⁻¹ * (pointEnd L sigma)^[r] a = n⁻¹ := by
  obtain ⟨a, ha⟩ := hLang F L G (sigma ^ r)
    (FiniteModelSteinbergPowerR11.domain_power F L G sigma hDomain r hr) n⁻¹
  refine ⟨a, ?_⟩
  rw [GroupSchemePointEndPowerR11.iterate_apply]
  exact ha

end Feit.FiniteModelLangWitnessR11
