import Feit.SourceScalarCommonLevelPointsR6
import Feit.ScalarLabelPointExtensionR6

/-! Actual torus zero extension leaves the full scalar point function unchanged.
No character, HC, or comparison hypothesis is used. -/
noncomputable section
namespace Feit.SourceScalarCommonLevelFullPointsR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open SourceScalarCommonLevelPointsR6 ScalarLabelPointExtensionR6

variable (L : Type) [Field L] (phi : MulAut Lˣ) (m M n : ℕ) (hdiv : m∣M)
  [Finite (fixedTorus phi m)] [Finite (fixedTorus phi M)]
  (lam : ScalarLabels L phi m n)

theorem pointPartition_value (x : fixedTorus phi M) :
    pointPartition L phi m M n hdiv lam x = pointLabel L phi m n lam x.val := by
  have he := congrFun (FinitePointPartitionInjectionR6.push_comp
    (DivisorTorusPairingR4.inclusion phi m M hdiv)
    (DivisorTorusPairingR4.inclusion_injective phi m M hdiv)
    (FinitePointPartitionLabelsR6.points (torusAutomorphism phi m).toEquiv lam)
    Subtype.val Subtype.val_injective) x.val
  rw [FinitePointPartitionInjectionR6.push_apply Subtype.val Subtype.val_injective] at he
  exact he

theorem pointLabel_labelsAt :
    pointLabel L phi M n (labelsAt L phi m M n hdiv lam)=pointLabel L phi m n lam := by
  unfold pointLabel
  rw [points_labelsAt]
  exact FinitePointPartitionInjectionR6.push_comp
    (DivisorTorusPairingR4.inclusion phi m M hdiv)
    (DivisorTorusPairingR4.inclusion_injective phi m M hdiv)
    (FinitePointPartitionLabelsR6.points (torusAutomorphism phi m).toEquiv lam)
    Subtype.val Subtype.val_injective

end Feit.SourceScalarCommonLevelFullPointsR6
