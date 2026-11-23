import Feit.LeftCentralizerRationalizationR7
import Feit.PairedSourceExtensionR7

/-! LEFT corrections in the SAME matrix subgroup leave both generated
paired algebraic groups unchanged, with full Frobenius still present. -/
noncomputable section
namespace Feit.PairedLeftCorrectionR7
open EmbeddedAutomorphismPairsR7 PairedSourceExtensionR7
variable {G H : Type*} [Group G] [Group H] (j : H→*G)

theorem element_left (l y : G) (a : pairs j) :
    (⟨l*y,a⟩ : Extension j)=SemidirectProduct.inl l*(⟨y,a⟩ : Extension j) := by
  apply SemidirectProduct.ext <;> simp

theorem B00_eq (M : Subgroup G) (t r : pairs j) (l z : G) (hl : l∈M) :
    B00 j M t r (l*z)=B00 j M t r z := by
  change TwoStepWordExtensionR7.middle (embedded j M)
    (⟨l*z,t⟩ : Extension j) (⟨1,r⟩ : Extension j)=_
  rw [element_left]
  exact LeftCentralizerRationalizationR7.middle_left (embedded j M)
    (SemidirectProduct.inl l) (⟨z,t⟩ : Extension j) (⟨1,r⟩ : Extension j) ⟨l,hl,rfl⟩

theorem B0_eq (M : Subgroup G) (a t r : pairs j) (l m y z : G) (hl : l∈M) (hm : m∈M) :
    B0 j M a t r (l*y) (m*z)=B0 j M a t r y z := by
  change TwoStepWordExtensionR7.upper (embedded j M)
    (⟨m*z,t⟩ : Extension j) (⟨1,r⟩ : Extension j) (⟨l*y,a⟩ : Extension j)=_
  rw [element_left,element_left]
  exact LeftCentralizerRationalizationR7.upper_left (embedded j M)
    (SemidirectProduct.inl m) (SemidirectProduct.inl l)
    (⟨z,t⟩ : Extension j) (⟨1,r⟩ : Extension j) (⟨y,a⟩ : Extension j) ⟨m,hm,rfl⟩ ⟨l,hl,rfl⟩
end Feit.PairedLeftCorrectionR7
