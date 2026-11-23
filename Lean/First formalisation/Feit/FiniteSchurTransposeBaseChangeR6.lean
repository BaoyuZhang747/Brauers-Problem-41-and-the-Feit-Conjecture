import Feit.FiniteSchurTransposeR6

/-! The actual constructed stable Schur transpose commutes with literal
coefficient maps between fields. Equality is proved on the derived Schur
basis, so rational omega identities can be transported to complex-valued
character calculations without an additional compatibility assumption. -/

noncomputable section
namespace Feit.FiniteSchurTransposeBaseChangeR6
open FiniteHomogeneousSymmetricR3 FiniteSchurHomogeneityR3 FiniteSchurSpanningR6
open FiniteSchurTransposeR6 HallLittlewoodIntegralBasisInputR3
open HallLittlewoodSchurTriangularityR3

variable (h : NormalizationDivisibilityInput) (hb : IntegralBasisInput h)
  (ht : SchurTriangularityInput h)
  {A R : Type*} [Field A] [Field R] (f : A →+* R) (n d : ℕ) (hdn : d ≤ n)

theorem coefficientMap_comp_transpose :
    (coefficientMap f n d).comp (schurTranspose h hb ht A n d hdn) =
      (schurTranspose h hb ht R n d hdn).comp (coefficientMap f n d) := by
  apply (schurBasis h hb ht A n d).ext
  intro μ
  simp only [LinearMap.comp_apply, schurBasis_apply, schurTranspose_schur,
    coefficientMap_schur]

theorem coefficientMap_transpose (p : space A n d) :
    coefficientMap f n d (schurTranspose h hb ht A n d hdn p) =
      schurTranspose h hb ht R n d hdn (coefficientMap f n d p) :=
  congrArg (fun T : space A n d →ₛₗ[f] space R n d => T p)
    (coefficientMap_comp_transpose h hb ht f n d hdn)

theorem val_map_transpose (p : space A n d) :
    MvPolynomial.map f (schurTranspose h hb ht A n d hdn p).val =
      (schurTranspose h hb ht R n d hdn (coefficientMap f n d p)).val :=
  congrArg Subtype.val (coefficientMap_transpose h hb ht f n d hdn p)

end Feit.FiniteSchurTransposeBaseChangeR6
