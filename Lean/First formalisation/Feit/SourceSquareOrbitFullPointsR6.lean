import Feit.SourceSquareOrbitLabelsR6
import Feit.ScalarLabelPointExtensionR6

/-! The squared-torus point partition and its literal inclusion retain the
full scalar point function. All maps are the actual identity on units. -/
noncomputable section
open scoped Classical
namespace Feit.SourceSquareOrbitFullPointsR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open SourceSquaredTorusPairingR6 SourceSquareOrbitLabelsR6
open ScalarLabelPointExtensionR6 FinitePointPartitionInjectionR6

variable (L : Type) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus (phi^2) d)] [Finite (fixedTorus phi (2*d))]
  (lam : ScalarLabels L (phi^2) d n)

theorem pointPartition_full :
    push Subtype.val (pointPartition L phi d n lam)=pointLabel L (phi^2) d n lam := by
  funext x
  by_cases hx : x∈fixedTorus (phi^2) d
  · let y : fixedTorus (phi^2) d := ⟨x,hx⟩
    change push Subtype.val (pointPartition L phi d n lam) (squareEquiv phi d y).val=
      pointLabel L (phi^2) d n lam y.val
    rw [push_apply Subtype.val Subtype.val_injective]
    rw [SourceSquareOrbitLabelsR6.pointPartition_at]
    exact (pointLabel_apply L (phi^2) d n lam y).symm
  · have hn : x∉Set.range (Subtype.val : fixedTorus phi (2*d) → Lˣ) := by
      rintro ⟨y,rfl⟩
      exact hx ((squareEquiv phi d).symm y).property
    rw [push_of_not_mem_range Subtype.val _ x hn,pointLabel_outside L (phi^2) d n lam x hx]

theorem included_value (M : ℕ) (hdiv : 2*d∣M) [Finite (fixedTorus phi M)]
    (x : fixedTorus phi M) :
    push (DivisorTorusPairingR4.inclusion phi (2*d) M hdiv)
      (pointPartition L phi d n lam) x=pointLabel L (phi^2) d n lam x.val := by
  have he := congrFun (push_comp
    (DivisorTorusPairingR4.inclusion phi (2*d) M hdiv)
    (DivisorTorusPairingR4.inclusion_injective phi (2*d) M hdiv)
    (pointPartition L phi d n lam) Subtype.val Subtype.val_injective) x.val
  rw [push_apply Subtype.val Subtype.val_injective] at he
  change _=(push Subtype.val (pointPartition L phi d n lam)) x.val at he
  rw [pointPartition_full] at he
  exact he

end Feit.SourceSquareOrbitFullPointsR6
