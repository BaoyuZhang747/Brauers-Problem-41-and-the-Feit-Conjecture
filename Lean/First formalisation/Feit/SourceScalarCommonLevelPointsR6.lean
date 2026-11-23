import Feit.FinitePointPartitionInjectionR6
import Feit.FiniteTorusCommonLevelLabelsR3
import Feit.SourceScalarDualOrbitsR5

/-! Actual scalar-point zero extension across a divisible torus period is
exactly dual-label norm inflation for the original same-psi pairing. This
constructs the label and proves the comparison; no norm/scalar allocation
premise, characteristic-map identity, or HC input is supplied. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceScalarCommonLevelPointsR6
open FiniteTorusCharacterFourierR3 BoundedPermutationOrbitsR3
open FinitePointPartitionLabelsR6 SourceScalarDualOrbitsR5

section Cast
variable {X : Type} [Finite X] (f : Equiv.Perm X)
  (P : X → YoungDiagram) (hP : ∀x,P (f x)=P x)
local instance pointFintype : Fintype X := Fintype.ofFinite _

private theorem cast_labels_apply (n : ℕ) (hr : (∑x:X,(P x).card)=n)
    (o : BoundedOrbits f n) :
    (cast (congrArg (Labels f) hr) (labels f P hP)).val o = descend f P hP o.val := by
  subst n
  rfl

private theorem points_cast_labels (n : ℕ) (hr : (∑x:X,(P x).card)=n) :
    points f (cast (congrArg (Labels f) hr) (labels f P hP)) = P := by
  subst n
  exact points_labels f P hP
end Cast

variable (L : Type) [Field L] (phi : MulAut Lˣ) (m M n : ℕ) (hdiv : m∣M)
  [Finite (fixedTorus phi m)] [Finite (fixedTorus phi M)]

local notation "fm" => MulEquiv.toEquiv (torusAutomorphism phi m)
local notation "fM" => MulEquiv.toEquiv (torusAutomorphism phi M)
local notation "j" => DivisorTorusPairingR4.inclusion phi m M hdiv
local instance oldFintype : Fintype (fixedTorus phi m) := Fintype.ofFinite _
local instance newFintype : Fintype (fixedTorus phi M) := Fintype.ofFinite _

variable (lam : ScalarLabels L phi m n)

def pointPartition : fixedTorus phi M → YoungDiagram :=
  FinitePointPartitionInjectionR6.push j (points fm lam)

theorem pointPartition_invariant (x : fixedTorus phi M) :
    pointPartition L phi m M n hdiv lam (fM x)=pointPartition L phi m M n hdiv lam x :=
  FinitePointPartitionInjectionR6.push_invariant j
    (DivisorTorusPairingR4.inclusion_injective phi m M hdiv) (points fm lam) fm fM
    (fun _ => Subtype.ext rfl) (points_invariant fm lam) x

theorem pointPartition_rank :
    (∑x:fixedTorus phi M,(pointPartition L phi m M n hdiv lam x).card)=n := by
  rw [pointPartition,FinitePointPartitionInjectionR6.push_sum j
    (DivisorTorusPairingR4.inclusion_injective phi m M hdiv)]
  exact points_sum fm lam

def labelsAt : ScalarLabels L phi M n :=
  cast (congrArg (Labels fM) (pointPartition_rank L phi m M n hdiv lam))
    (labels fM (pointPartition L phi m M n hdiv lam)
      (pointPartition_invariant L phi m M n hdiv lam))

theorem labelsAt_apply (o : BoundedOrbits fM n) :
    (labelsAt L phi m M n hdiv lam).val o =
      descend fM (pointPartition L phi m M n hdiv lam)
        (pointPartition_invariant L phi m M n hdiv lam) o.val :=
  cast_labels_apply fM _ _ n (pointPartition_rank L phi m M n hdiv lam) o

theorem points_labelsAt : points fM (labelsAt L phi m M n hdiv lam)=
    pointPartition L phi m M n hdiv lam :=
  points_cast_labels fM _ _ n (pointPartition_rank L phi m M n hdiv lam)

theorem points_labelsAt_inclusion (x : fixedTorus phi m) :
    points fM (labelsAt L phi m M n hdiv lam) (j x)=points fm lam x := by
  rw [points_labelsAt,pointPartition,FinitePointPartitionInjectionR6.push_apply j
    (DivisorTorusPairingR4.inclusion_injective phi m M hdiv)]

theorem points_labelsAt_outside (x : fixedTorus phi M) (hx : x∉Set.range j) :
    points fM (labelsAt L phi m M n hdiv lam) x=⊥ := by
  rw [points_labelsAt,pointPartition]
  exact FinitePointPartitionInjectionR6.push_of_not_mem_range j (points fm lam) x hx

variable (F : Type) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]
  [IsAlgClosed L] (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (Q : ℤ) (hphi : ∀x,phi x=x^Q) (hQ : (Q:L)=0)
  (hpower : ∀d:ℕ,0<d → Q^d≠1 ∧ Q^d≠-1)
  (hm : 0<m) (hM : 0<M) (hcover : ∀d:ℕ,0<d → d≤n → d∣m)

include hpower hcover in
theorem norm_preimage (x : fixedTorus phi m)
    (hx : 0<orbitDegree fm (Quotient.mk _ x) ∧ orbitDegree fm (Quotient.mk _ x)≤n) :
    ((boundedOrbitEquiv F L p psi phi Q hphi hQ M hM n).symm
      (FiniteTorusCommonLevelOrbitsR3.boundedEquiv L phi Q hphi hpower m M n hm hM hdiv hcover
        (boundedOrbitEquiv F L p psi phi Q hphi hQ m hm n ⟨Quotient.mk _ x,hx⟩))).val =
      Quotient.mk _ (j x) := by
  apply (scalarOrbitEquiv F L p psi phi Q hphi hQ M hM).injective
  let em := boundedOrbitEquiv F L p psi phi Q hphi hQ M hM n
  change (em (em.symm _)).val = _
  rw [em.apply_symm_apply]
  change Quotient.mk _ (ScalarTorusNormDivisorsR3.inflateTo phi M m hdiv
    (SourceScalarDeterminantBridgeR5.dualCharacter F L p psi phi Q hphi hQ m hm x)) =
    Quotient.mk _ (SourceScalarDeterminantBridgeR5.dualCharacter F L p psi phi Q hphi hQ M hM (j x))
  apply congrArg (Quotient.mk _)
  exact (SourceScalarTorusPairingR4.norm_compat L p
    (SourceFiniteFieldConventionR5.torsionConvention F L p psi) phi Q hphi hQ M m hM hm hdiv x).symm

include hpower hcover in
theorem dual_labelsAt :
    SourceScalarDualOrbitsR5.labelsEquiv F L p psi phi Q hphi hQ M hM n
      (labelsAt L phi m M n hdiv lam) =
    FiniteTorusCommonLevelLabelsR3.labelsEquiv L phi Q hphi hpower m M n hm hM hdiv hcover
      (SourceScalarDualOrbitsR5.labelsEquiv F L p psi phi Q hphi hQ m hm n lam) := by
  apply Subtype.ext
  funext z
  obtain ⟨a,rfl⟩ := (FiniteTorusCommonLevelOrbitsR3.boundedEquiv L phi Q hphi hpower
    m M n hm hM hdiv hcover).surjective z
  obtain ⟨o,rfl⟩ := (boundedOrbitEquiv F L p psi phi Q hphi hQ m hm n).surjective a
  rw [FiniteTorusCommonLevelLabelsR3.labelsEquiv_apply,SourceScalarDualOrbitsR5.labelsEquiv_apply]
  change (labelsAt L phi m M n hdiv lam).val _=lam.val o
  rw [labelsAt_apply]
  rcases o with ⟨o,ho⟩
  induction o using Quotient.inductionOn with
  | h x =>
    rw [norm_preimage L phi m M n hdiv F p psi Q hphi hQ hpower hm hM hcover x ho]
    change pointPartition L phi m M n hdiv lam (j x)=_
    rw [pointPartition,FinitePointPartitionInjectionR6.push_apply j
      (DivisorTorusPairingR4.inclusion_injective phi m M hdiv)]
    exact extend_apply fm lam ⟨Quotient.mk _ x,ho⟩

end Feit.SourceScalarCommonLevelPointsR6
