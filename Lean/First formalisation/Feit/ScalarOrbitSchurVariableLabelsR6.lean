import Feit.MultialphabetSchurVariableStabilityR6
import Feit.ScalarOrbitSchurLabelsR6

/-! Stable finite-variable reindexing retains exactly the actual scalar
partition label, including the usual-label transpose convention. -/

noncomputable section
open scoped Classical
namespace Feit.ScalarOrbitSchurVariableLabelsR6
open BoundedPermutationOrbitsR3 ScalarOrbitSchurLabelsR6
open MultialphabetHLVariableStabilityR6 MultialphabetNormalizedBaseChangeR3

variable {X : Type*} [Finite X] (f : Equiv.Perm X)
local instance orbitFintype : Fintype (Orbits f) := Fintype.ofFinite _

variable (m n N : ℕ) (hNm : N≤m) (hmn : m≤n)

theorem ofIndex_truncate (i : MultialphabetSchurBasisR6.Index (orbitDegree f) n N) :
    ofIndex f m N (indexEquiv (orbitDegree f) m n N hNm hmn i)=ofIndex f n N i := by
  apply Subtype.ext
  funext o
  rw [ofIndex_apply,ofIndex_apply]
  apply congrArg YoungDiagram.transpose
  exact congrFun (indexEquiv_labels (orbitDegree f) m n N hNm hmn i) o.val

theorem points_truncate (i : MultialphabetSchurBasisR6.Index (orbitDegree f) n N) :
    FinitePointPartitionLabelsR6.points f
      (ofIndex f m N (indexEquiv (orbitDegree f) m n N hNm hmn i)) =
    FinitePointPartitionLabelsR6.points f (ofIndex f n N i) := by
  rw [ofIndex_truncate]

end Feit.ScalarOrbitSchurVariableLabelsR6
