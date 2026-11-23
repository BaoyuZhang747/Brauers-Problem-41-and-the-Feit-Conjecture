import Feit.TypeA4PairCartanChangeR20
import Feit.TypeA4CanonicalGlueR20

/-! The checked integral coordinate change followed by the actual glue
equivalence. Standard coefficient vectors map to the prescribed canonical
rows. The original quotient attachment and Gram calculation are separate. -/
namespace Feit.TypeA4CanonicalBasisR20
open TypeA4PairCartanCertificateR20 TypeA4PairCartanChangeR20
open TypeA4CanonicalGlueR20

def basisEquiv : (Fin 8 → ℤ) ≃ₗ[ℤ] glue :=
  coordinateChange.trans intLinearEquiv

theorem basisEquiv_apply (a : Fin 8 → ℤ) :
    (basisEquiv a).val = synthesis (coordinateChange a) := rfl

theorem basisEquiv_symm_apply (c : glue) :
    basisEquiv.symm c = coordinateChange.symm (coefficients c.val) := rfl

theorem basisEquiv_single (i : Fin 8) :
    (basisEquiv (Pi.single i 1)).val = canonicalRows i := by
  rw [basisEquiv_apply, coordinateChange_single]
  funext j
  rw [synthesis_eq_rows, basis_mul_glue]

theorem canonicalRows_mem (i : Fin 8) : canonicalRows i ∈ glue := by
  rw [← basisEquiv_single]
  exact (basisEquiv (Pi.single i 1)).property

end Feit.TypeA4CanonicalBasisR20
