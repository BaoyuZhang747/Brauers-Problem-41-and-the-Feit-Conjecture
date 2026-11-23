import Feit.UnitaryCommonSchurLabelsR6
import Feit.SourceScalarCommonLevelPointsR6

/-! The genuine target index of an arbitrary original GU scalar label in
any stable common alphabet gives exactly the SAME original own-rank dual
label. The point partition is literal zero extension along scalar inclusion;
rank, target diagrams and same-psi norm compatibility are proved. No HC,
character comparison, marked coefficient, or label equality is assumed. -/
noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryCommonUpperLabelR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteUnitaryEigenKernelProfilesR3 ActualSourceScalarLabelsR5
open BoundedPermutationOrbitsR3 FinitePointPartitionLabelsR6
open UnitaryCommonSchurLabelsR6

section Generic
variable {X : Type} [Finite X] (f : Equiv.Perm X)
local instance genericOrbitFintype : Fintype (Orbits f) := Fintype.ofFinite _
private theorem ofIndex_cast_target
    (P : X → YoungDiagram) (hP : ∀x,P (f x)=P x) (N n : ℕ)
    (hr : MarkedSquareOrbitVectorsR6.rank f P hP=n)
    (hn : MarkedSquareOrbitVectorsR6.rank f P hP≤N)
    (o : BoundedOrbits f n) :
    (ScalarOrbitSchurLabelsR6.ofIndex f N n
      (cast (congrArg (fun r => MultialphabetSchurBasisR6.Index (orbitDegree f) N r) hr)
        (MarkedSquareOrbitVectorsR6.targetIndex f P hP N hn))).val o = descend f P hP o.val := by
  subst n
  exact ScalarOrbitSchurLabelsR6.ofIndex_target f P hP N hn o
end Generic

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (N n : ℕ) (hn : n≤N)

local notation "phi" => inverseFrobenius F L
local notation "m" => commonLevel n
local notation "M" => period N
local notation "f" => permutation F L N
local notation "hdiv" => factorial_dvd_period N n hn
local instance finiteOld : Finite (fixedTorus phi m) :=
  (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L m (commonLevel_pos n)).to_subtype

variable (lam : UnitaryScalarLabels F L n)
local notation "P" => SourceScalarCommonLevelPointsR6.pointPartition L phi m M n hdiv lam
local notation "hP" => SourceScalarCommonLevelPointsR6.pointPartition_invariant L phi m M n hdiv lam

theorem point_rank : MarkedSquareOrbitVectorsR6.rank f P hP=n := by
  unfold MarkedSquareOrbitVectorsR6.rank
  rw [descend_weighted_sum]
  exact SourceScalarCommonLevelPointsR6.pointPartition_rank L phi m M n hdiv lam

def targetIndex : UnitaryCommonSchurLabelsR6.Index F L N n :=
  cast (congrArg (fun r => MultialphabetSchurBasisR6.Index (orbitDegree f) N r)
    (point_rank F L N n hn lam))
    (MarkedSquareOrbitVectorsR6.targetIndex f P hP N ((point_rank F L N n hn lam).trans_le hn))

theorem targetIndex_label (o : BoundedOrbits f n) :
    (ScalarOrbitSchurLabelsR6.ofIndex f N n (targetIndex F L N n hn lam)).val o =
      descend f P hP o.val :=
  ofIndex_cast_target f P hP N n (point_rank F L N n hn lam)
    ((point_rank F L N n hn lam).trans_le hn) o

theorem ofIndex_target :
    ScalarOrbitSchurLabelsR6.ofIndex f N n (targetIndex F L N n hn lam) =
      SourceScalarCommonLevelPointsR6.labelsAt L phi m M n hdiv lam := by
  apply Subtype.ext
  funext o
  rw [targetIndex_label,SourceScalarCommonLevelPointsR6.labelsAt_apply]

variable (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)

theorem labelEquiv_target :
    labelEquiv F L p psi N n hn (targetIndex F L N n hn lam) =
      ActualSourceScalarLabelsR5.unitaryLabelsEquiv F L p psi n lam := by
  apply (FiniteTorusCommonLevelLabelsR3.unitaryLabelsEquiv F L n M (period_pos N) hdiv).injective
  rw [labelEquiv_at,ofIndex_target]
  exact SourceScalarCommonLevelPointsR6.dual_labelsAt L phi m M n hdiv lam F p psi
    (-(Nat.card F:ℤ)) (ActualSourceScalarLabelsR5.unitary_power F L)
    (ActualSourceScalarLabelsR5.unitary_cast_zero F L)
    (FiniteDualOrbitPowersR3.unitary_power_conditions F)
    (commonLevel_pos n) (period_pos N) (fun _ hd hdn => Nat.dvd_factorial hd hdn)

end Feit.MarkedUnitaryCommonUpperLabelR6
