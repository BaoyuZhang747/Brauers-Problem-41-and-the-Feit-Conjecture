import Feit.OrdinaryFieldLocalGlobalUpperR32

/-! Identify the original character field K with its canonical copy in the
fixed finite ambient E, before choosing each local cyclotomic embedding. -/
noncomputable section
namespace Feit.OrdinaryFieldOriginalBaseR33
open NumberField IsDedekindDomain OrdinaryFieldLocalGlobalUpperR32
set_option Elab.async false

variable {S : Type*} [Group S] [Finite S] (phi : MulAut S)
  (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
  (alpha : cyclotomicClosureˣ)

local notation "E" => coefficientField phi K hK hI alpha
local notation "Base" => baseField phi K hK hI alpha

local instance completionCharZero (v : Places phi K hK hI alpha) :
    CharZero (v.adicCompletion Base) :=
  charZero_of_injective_ringHom (algebraMap Base (v.adicCompletion Base)).injective

def localBaseEmbedding (v : Places phi K hK hI alpha) :
    K →ₐ[ℚ] v.adicCompletion Base :=
  ((algebraMap Base (v.adicCompletion Base)).toRatAlgHom).comp
    (IntermediateField.restrictAlgEquiv (finiteAmbient phi K hK hI alpha).base_le).toAlgHom

variable {v : Places phi K hK hI alpha}
  (M : CyclotomicLocalKummer.LocalModel Base E v)

attribute [local instance] G2CoxeterLocalModelR29.closureCharZero

theorem base_compatibility (j : cyclotomicClosure →ₐ[ℚ] M.closure)
    (hj : ∀ x : E,
      j (IntermediateField.inclusion
        (finiteAmbient phi K hK hI alpha).toAmbient.field_le_closure x) =
        M.coefficientEmbedding x)
    (z : cyclotomicClosure) (hz : (z : ℂ) ∈ K) :
    j z = algebraMap (v.adicCompletion Base) M.closure
      (localBaseEmbedding phi K hK hI alpha v ⟨z, hz⟩) := by
  exact G2CoxeterLocalModelR29.compatible_base E Base M
    (finiteAmbient phi K hK hI alpha).toAmbient.field_le_closure j hj
    (IntermediateField.restrictAlgEquiv (finiteAmbient phi K hK hI alpha).base_le ⟨z, hz⟩)

end Feit.OrdinaryFieldOriginalBaseR33
