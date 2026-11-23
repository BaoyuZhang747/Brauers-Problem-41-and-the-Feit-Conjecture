import Feit.UnitaryPureHCLabelsR6
import Feit.MarkedDoubledTorusFoldR6

/-! The literal marked target Schur index on the doubled torus gives the
original own-rank GU label. The same psi pairing intertwines actual scalar
inclusion and norm inflation. No HC, coefficient or label equality is input. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryPureUpperLabelR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ActualSourceScalarLabelsR5 SourceScalarDualOrbitsR5 BoundedPermutationOrbitsR3
open MarkedDoubledTorusFoldR6 FinitePointPartitionLabelsR6

section Generic
variable {X : Type} [Finite X] (f : Equiv.Perm X)
local instance genericOrbitFintype : Fintype (Orbits f) := Fintype.ofFinite _

private theorem ofIndex_cast_target
    (P : X → YoungDiagram) (hP : ∀x,P (f x)=P x) (n N : ℕ)
    (hr : MarkedSquareOrbitVectorsR6.rank f P hP=N)
    (hn : MarkedSquareOrbitVectorsR6.rank f P hP≤n)
    (o : BoundedOrbits f N) :
    (ScalarOrbitSchurLabelsR6.ofIndex f n N
      (cast (congrArg (fun r => MultialphabetSchurBasisR6.Index (orbitDegree f) n r) hr)
        (MarkedSquareOrbitVectorsR6.targetIndex f P hP n hn))).val o = descend f P hP o.val := by
  subst N
  exact ScalarOrbitSchurLabelsR6.ofIndex_target f P hP n hn o
end Generic

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L] (l : ℕ)

local notation "phi" => inverseFrobenius F L
local notation "d" => UnitaryPureHCLabelsR6.level l
local notation "f" => UnitaryPureHCLabelsR6.upperPermutation F L l

local instance finiteOld : Finite (fixedTorus phi d) :=
  (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L d (commonLevel_pos (2*l))).to_subtype
local instance finiteSquare : Finite (fixedTorus (phi^2) d) :=
  MarkedQuadraticOutsideLabelsR6.squareFinite F L (2*l)
local instance finiteNew : Finite (fixedTorus phi (2*d)) :=
  (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L (2*d)
    (Nat.mul_pos (by decide) (commonLevel_pos (2*l)))).to_subtype
local instance orbitFintype : Fintype (Orbits f) := Fintype.ofFinite _

variable (lam : UnitaryScalarLabels F L (2*l))
local notation "P" => pointPartition L phi d (2*l) lam
local notation "hP" => pointPartition_invariant L phi d (2*l) lam
local notation "hr" => pointPartition_rank L phi d (2*l) lam

def targetIndex : UnitaryPureHCLabelsR6.Index F L l :=
  cast (congrArg (fun r => MultialphabetSchurBasisR6.Index (orbitDegree f) (2*l) r) hr)
    (MarkedSquareOrbitVectorsR6.targetIndex f P hP (2*l) (hr).le)

theorem targetIndex_label (o : BoundedOrbits f (2*l)) :
    (ScalarOrbitSchurLabelsR6.ofIndex f (2*l) (2*l) (targetIndex F L l lam)).val o =
      descend f P hP o.val :=
  ofIndex_cast_target f P hP (2*l) (2*l) hr (hr).le o

variable (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)

private theorem norm_preimage (x : fixedTorus phi d)
    (hx : 0<orbitDegree (torusAutomorphism phi d).toEquiv (Quotient.mk _ x) ∧
      orbitDegree (torusAutomorphism phi d).toEquiv (Quotient.mk _ x)≤2*l) :
    ((boundedOrbitEquiv F L p psi phi (-(Nat.card F:ℤ)) (unitary_power F L) (unitary_cast_zero F L)
      (2*d) (Nat.mul_pos (by decide) (commonLevel_pos (2*l))) (2*l)).symm
      (FiniteTorusCommonLevelOrbitsR3.unitaryEquiv F L (2*l) (2*d)
        (Nat.mul_pos (by decide) (commonLevel_pos (2*l))) (dvd_mul_left _ _)
        (unitaryOrbitEquiv F L p psi (2*l) ⟨Quotient.mk _ x,hx⟩))).val =
      Quotient.mk _ (inclusion L phi d x) := by
  apply (scalarOrbitEquiv F L p psi phi (-(Nat.card F:ℤ))
    (unitary_power F L) (unitary_cast_zero F L) (2*d)
    (Nat.mul_pos (by decide) (commonLevel_pos (2*l)))).injective
  let em := boundedOrbitEquiv F L p psi phi (-(Nat.card F:ℤ))
    (unitary_power F L) (unitary_cast_zero F L) (2*d)
    (Nat.mul_pos (by decide) (commonLevel_pos (2*l))) (2*l)
  change (em (em.symm _)).val = _
  rw [em.apply_symm_apply]
  change Quotient.mk _ (ScalarTorusNormDivisorsR3.inflateTo phi (2*d) d (dvd_mul_left _ _)
    (SourceScalarDeterminantBridgeR5.dualCharacter F L p psi phi (-(Nat.card F:ℤ))
      (unitary_power F L) (unitary_cast_zero F L) d (commonLevel_pos (2*l)) x)) =
    Quotient.mk _ (SourceScalarDeterminantBridgeR5.dualCharacter F L p psi phi (-(Nat.card F:ℤ))
      (unitary_power F L) (unitary_cast_zero F L) (2*d)
      (Nat.mul_pos (by decide) (commonLevel_pos (2*l))) (inclusion L phi d x))
  apply congrArg (Quotient.mk _)
  exact (SourceScalarTorusPairingR4.norm_compat L p
    (SourceFiniteFieldConventionR5.torsionConvention F L p psi) phi (-(Nat.card F:ℤ))
    (unitary_power F L) (unitary_cast_zero F L) (2*d) d
    (Nat.mul_pos (by decide) (commonLevel_pos (2*l))) (commonLevel_pos (2*l))
    (dvd_mul_left _ _) x).symm

theorem upperLabel_target :
    UnitaryPureHCLabelsR6.upperLabel F L p psi l (targetIndex F L l lam) =
      unitaryLabelsEquiv F L p psi (2*l) lam := by
  apply (FiniteTorusCommonLevelLabelsR3.unitaryLabelsEquiv F L (2*l) (2*d)
    (Nat.mul_pos (by decide) (commonLevel_pos (2*l))) (dvd_mul_left _ _)).injective
  rw [UnitaryPureHCLabelsR6.upperLabel_at]
  apply Subtype.ext
  funext z
  obtain ⟨a,rfl⟩ := (FiniteTorusCommonLevelOrbitsR3.unitaryEquiv F L (2*l) (2*d)
    (Nat.mul_pos (by decide) (commonLevel_pos (2*l))) (dvd_mul_left _ _)).surjective z
  obtain ⟨o,rfl⟩ := (unitaryOrbitEquiv F L p psi (2*l)).surjective a
  rw [FiniteTorusCommonLevelLabelsR3.unitaryLabelsEquiv_apply,unitaryLabelsEquiv_apply]
  change (ScalarOrbitSchurLabelsR6.ofIndex f (2*l) (2*l) (targetIndex F L l lam)).val _=lam.val o
  rw [targetIndex_label]
  rcases o with ⟨o,ho⟩
  induction o using Quotient.inductionOn with
  | h x =>
    rw [norm_preimage F L l p psi x ho]
    change pointPartition L phi d (2*l) lam (inclusion L phi d x)=_
    rw [pointPartition,FinitePointPartitionInjectionR6.push_apply _ (inclusion_injective L phi d)]
    exact extend_apply (torusAutomorphism phi d).toEquiv lam ⟨Quotient.mk _ x,ho⟩

end Feit.MarkedUnitaryPureUpperLabelR6