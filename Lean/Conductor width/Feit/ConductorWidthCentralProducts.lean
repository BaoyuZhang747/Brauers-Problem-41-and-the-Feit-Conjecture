import Feit.ConductorWidthCentralQuadraticUnique
import Feit.ConductorWidthPairProducts
import Mathlib.GroupTheory.FiniteAbelian.Duality

/-! The actual products of the norm-one group's complex linear characters.
These are the two determinant normalization identities: the full dual product
is the central quadratic character, and the product of odd-parity characters
is trivial. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidthUnitary
open ConductorWidth ConductorWidthUnitaryHeisenberg
variable (q : ℕ) [Fact q.Prime]

local instance centralDualFintype : Fintype (normOne q →* ℂˣ) := Fintype.ofFinite _

theorem central_characters_product (hq : Admissible q) :
    (∏ χ : normOne q →* ℂˣ, χ) = centralQuadratic q hq :=
  product_all_eq_involution (centralQuadratic q hq) (centralQuadratic_inverse q hq)
    (self_inverse_eq_one_or_centralQuadratic q hq)

theorem central_odd_characters_product (hq : Admissible q) :
    (∏ χ ∈ (Finset.univ : Finset (normOne q →* ℂˣ)).filter
      (fun χ => χ (normOneNegation q) ≠ 1), χ) = 1 := by
  simpa only [MonoidHom.eval, MonoidHom.flip, MonoidHom.coe_mk,
    OneHom.coe_mk, MonoidHom.id_apply] using
    product_nontrivial_parity_eq_one (MonoidHom.eval (normOneNegation q))
      (centralQuadratic q hq) (centralQuadratic_negation q hq)
      (self_inverse_eq_one_or_centralQuadratic q hq)

theorem central_characters_product_apply (hq : Admissible q) (z : normOne q) :
    (∏ χ : normOne q →* ℂˣ, χ z) = centralQuadratic q hq z := by
  simpa only [MonoidHom.finsetProd_apply] using
    congrArg (fun χ : normOne q →* ℂˣ => χ z) (central_characters_product q hq)

theorem central_odd_characters_product_apply (hq : Admissible q) (z : normOne q) :
    (∏ χ ∈ (Finset.univ : Finset (normOne q →* ℂˣ)).filter
      (fun χ => χ (normOneNegation q) ≠ 1), χ z) = 1 := by
  simpa only [MonoidHom.finsetProd_apply, MonoidHom.one_apply] using
    congrArg (fun χ : normOne q →* ℂˣ => χ z) (central_odd_characters_product q hq)

end Feit.ConductorWidthUnitary
