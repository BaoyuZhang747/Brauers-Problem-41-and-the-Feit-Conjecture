import Feit.E7MixedOriginalQuotientModelR49

/-! The original quotient model and the kernel quotient model are the SAME
canonical equivalence. Equality follows on representatives from their native
mk formulas, removing a model-matching premise in the original final caller. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7MixedOriginalCanonicalModelR49
open E7MixedQuotientCocycleR48 E7MixedOriginalQuotientModelR49

theorem original_canonical_model_eq
    {D : Type} [Group D] [Finite D]
    (S : Subgroup D) [S.Normal] (eD : D⧸S ≃* C2)
    (f : ℕ) (act : Cf f→*MulAut D)
    (hstable : ∀ c, S.map (act c).toMonoidHom=S) :
    originalQuotientEquiv S eD f act hstable (normal S eD f act hstable)
      (quotientMap_kernel S eD f act hstable)=quotientEquiv S eD f act hstable := by
  apply MulEquiv.ext
  intro q
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (normal S eD f act hstable) q
  exact (originalQuotientEquiv_mk S eD f act hstable
    (normal S eD f act hstable) (quotientMap_kernel S eD f act hstable) x).trans
    (quotientEquiv_mk S eD f act hstable x).symm

set_option pp.maxSteps 20000 in
#check original_canonical_model_eq
end Feit.E7MixedOriginalCanonicalModelR49
