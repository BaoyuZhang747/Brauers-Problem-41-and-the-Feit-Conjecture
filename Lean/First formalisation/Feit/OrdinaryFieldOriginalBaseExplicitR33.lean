import Feit.OrdinaryFieldLocalGlobalUpperR32
import Feit.G2CoxeterOriginalGlobalUpperR29

/-! Original K and the actual completion, with every model binder explicit.
The earlier Base44 missing export is retained as rejected evidence. -/
noncomputable section
set_option Elab.async false
set_option autoImplicit false
namespace Feit.OrdinaryFieldOriginalBaseExplicitR33
open NumberField IsDedekindDomain OrdinaryFieldLocalGlobalUpperR32

attribute [local instance] G2CoxeterLocalModelR29.completionCharZero
  G2CoxeterLocalModelR29.closureCharZero

def localBaseEmbedding {S : Type*} [Group S] [Finite S] (phi : MulAut S)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
    (alpha : cyclotomicClosureˣ) (v : Places phi K hK hI alpha) :
    K →ₐ[ℚ] v.adicCompletion (baseField phi K hK hI alpha) :=
  ((algebraMap (baseField phi K hK hI alpha)
    (v.adicCompletion (baseField phi K hK hI alpha))).toRatAlgHom).comp
      (IntermediateField.restrictAlgEquiv
        (finiteAmbient phi K hK hI alpha).base_le).toAlgHom

theorem base_compatibility {S : Type*} [Group S] [Finite S] (phi : MulAut S)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
    (alpha : cyclotomicClosureˣ) (v : Places phi K hK hI alpha)
    (M : CyclotomicLocalKummer.LocalModel (baseField phi K hK hI alpha)
      (coefficientField phi K hK hI alpha) v)
    (j : cyclotomicClosure →ₐ[ℚ] M.closure)
    (hj : ∀ x : coefficientField phi K hK hI alpha,
      j (IntermediateField.inclusion
        (finiteAmbient phi K hK hI alpha).toAmbient.field_le_closure x) =
        M.coefficientEmbedding x)
    (z : cyclotomicClosure) (hz : (z : ℂ) ∈ K) :
    j z = algebraMap (v.adicCompletion (baseField phi K hK hI alpha)) M.closure
      (localBaseEmbedding phi K hK hI alpha v ⟨z, hz⟩) := by
  exact G2CoxeterOriginalGlobalUpperR29.restricted_base_compatibility
    (coefficientField phi K hK hI alpha) K (finiteAmbient phi K hK hI alpha).base_le
    (finiteAmbient phi K hK hI alpha).toAmbient.field_le_closure M j hj ⟨z, hz⟩

end Feit.OrdinaryFieldOriginalBaseExplicitR33
