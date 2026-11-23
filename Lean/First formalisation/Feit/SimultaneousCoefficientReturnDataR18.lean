import Feit.CoefficientResponseDataR18

/-! One normalization family and one extension precede all permitted
coefficient responses. The fixedness predicate is evaluated at that same
family, extension and response. This record supplies no witnesses itself. -/
namespace Feit.SimultaneousCoefficientReturnDataR18

structure Data {Γ : Type*} (Family Extension : Type*)
    (Allowed : Γ → Prop) (Response : Extension → Γ → Type*)
    (Fixed : Family → ∀ E γ, Response E γ → Prop) where
  normalizations : Family
  extension : Extension
  response : ∀ γ, Allowed γ →
    ∃ R : Response extension γ, Fixed normalizations extension γ R

end Feit.SimultaneousCoefficientReturnDataR18
