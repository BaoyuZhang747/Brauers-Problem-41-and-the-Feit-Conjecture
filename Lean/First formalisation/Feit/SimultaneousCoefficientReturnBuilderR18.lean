import Feit.SimultaneousCoefficientReturnDataR18

/-! Assemble one already fixed family and extension from its existing
responses and a proof that each same response fixes that family. -/
namespace Feit.SimultaneousCoefficientReturnBuilderR18

def ofResponses {Γ Family Extension : Type*}
    {Allowed : Γ → Prop} {Response : Extension → Γ → Type*}
    {Fixed : Family → ∀ E γ, Response E γ → Prop}
    (family : Family) (ext : Extension)
    (available : ∀ γ, Allowed γ → Nonempty (Response ext γ))
    (fixed : ∀ γ (R : Response ext γ), Fixed family ext γ R) :
    SimultaneousCoefficientReturnDataR18.Data Family Extension Allowed Response Fixed where
  normalizations := family
  extension := ext
  response γ h := by
    obtain ⟨R⟩ := available γ h
    exact ⟨R, fixed γ R⟩

end Feit.SimultaneousCoefficientReturnBuilderR18
