import Feit.RationalA4TensorWitnessR21

/-! A selected adapted wall and its tensor conclusion. The predicates are
parameters; the record supplies no inhabitant or tensor-action premise. -/
namespace Feit.AdaptedTensorTargetDataR21

structure Data (W I : Type*) (Wall : W → I → Prop) (Tensor : I → Prop) where
  w : W
  i : I
  wall : Wall w i
  tensor : Tensor i

end Feit.AdaptedTensorTargetDataR21
