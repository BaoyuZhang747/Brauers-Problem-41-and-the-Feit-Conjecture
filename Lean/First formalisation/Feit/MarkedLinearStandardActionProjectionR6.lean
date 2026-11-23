import Feit.MarkedLinearStandardActionsR6
import Feit.MarkedLinearPacketCovarianceR6

/-! Every concrete field/graph standard action restricts to the original
parabolic and Levi and commutes with the actual diagonal projection. -/

noncomputable section
namespace Feit.MarkedLinearStandardActionProjectionR6
open MarkedLinearParabolicGeometryR6 MarkedLinearParabolicProjectionR6
open MarkedLinearStandardActionsR6 MatrixGraphFrobeniusR3

variable (K : Type) [Field K] (l v : ℕ)

def parabolicAction (s : standardActions K l v) : MulAut (parabolic K l v) :=
  MarkedLinearPacketCovarianceR6.parabolicAutomorphism K l v s.val (parabolic_mem_iff K l v s)

def leviAction (s : standardActions K l v) : MulAut (levi K l v) :=
  MarkedLinearPacketCovarianceR6.leviAutomorphism K l v s.val (levi_mem_iff K l v s)

theorem parabolicAction_val (s : standardActions K l v) (g : parabolic K l v) :
    (parabolicAction K l v s g).val=s.val g.val := rfl

theorem leviAction_val (s : standardActions K l v) (g : levi K l v) :
    (leviAction K l v s g).val=s.val g.val := rfl

theorem projection_square (s : standardActions K l v) (g : parabolic K l v) :
    leviProjection K l v (parabolicAction K l v s g)=
      leviAction K l v s (leviProjection K l v g) := by
  rcases s with ⟨s,hs⟩
  rcases hs with ⟨τ,rfl|rfl⟩
  · apply Subtype.ext
    exact MarkedLinearCoefficientAutomorphismsR6.projection_coefficients K l v τ g
  · apply Subtype.ext
    let z : parabolic K l v := ⟨MarkedLinearGraphAutomorphismR6.graph K l v g.val,
      (MarkedLinearGraphAutomorphismR6.parabolic_mem_iff K l v g.val).mpr g.property⟩
    change (leviProjection K l v ⟨coefficients τ z.val,_⟩).val=
      coefficients τ (MarkedLinearGraphAutomorphismR6.graph K l v (leviProjection K l v g).val)
    calc
      _ = coefficients τ (leviProjection K l v z).val :=
        MarkedLinearCoefficientAutomorphismsR6.projection_coefficients K l v τ z
      _ = _ := congrArg (coefficients τ) (MarkedProjectionAutomorphismsR6.linear_graph K l v g)

theorem leviAction_normal_form (s : standardActions K l v) :
    ∃ τ : K ≃+* K,
      leviAction K l v s=MarkedLinearPacketCovarianceR6.leviAutomorphism K l v
        (coefficients τ) (MarkedLinearCoefficientAutomorphismsR6.levi_mem_iff K l v τ) ∨
      leviAction K l v s=MarkedLinearPacketCovarianceR6.leviAutomorphism K l v
        (coefficients τ) (MarkedLinearCoefficientAutomorphismsR6.levi_mem_iff K l v τ)*
        MarkedLinearPacketCovarianceR6.leviAutomorphism K l v
          (MarkedLinearGraphAutomorphismR6.graph K l v)
          (MarkedLinearGraphAutomorphismR6.levi_mem_iff K l v) := by
  obtain ⟨τ,hs|hs⟩ := s.property
  · refine ⟨τ,Or.inl ?_⟩
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun a : MulAut (ambient K l v) => a x.val) hs
  · refine ⟨τ,Or.inr ?_⟩
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun a : MulAut (ambient K l v) => a x.val) hs

end Feit.MarkedLinearStandardActionProjectionR6
