import Feit.ScalarLabelReflectionGroupR7
import Feit.WeightBlockReflectionLiftR7

/-! One original-index reflection simultaneously reversing the actual
Frobenius and the induced affine block actions. The return permutation in
each Frobenius cycle is retained. The paired-generator discrepancy is
proved to preserve each weight, without assuming an involutive index lift. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelSimultaneousIndexReflectionR7
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelAllGraphWeightsR6 ScalarLabelAffineOrbitActionR6
open ScalarLabelReflectionGroupR7 WeightCommutingLiftGroupR7
open WeightFiberPermutationR6 WeightBlockReversalR7 WeightedZeroGradeBlocksR3

variable (L : Type*) [Field L] (sigma phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n) (z : Lˣ)
  (hgraph : ∀x,weight L phi d n lam (z*x⁻¹)=weight L phi d n lam x)
local notation "S" => Index L phi d n lam
local notation "W" => sourceWeights L phi d n lam z hgraph
variable (e : Equiv.Perm (Index L phi d n lam))
  (he : ∀i j,sourceWeights L phi d n lam z hgraph (e i)=sourceWeights L phi d n lam z hgraph (e j) ↔
    sourceWeights L phi d n lam z hgraph i=sourceWeights L phi d n lam z hgraph j)
local notation "R" => reflection L sigma phi d n lam z hgraph e he
local notation "E" => weightPermutation S W e he

theorem reflection_frobenius (a : Weight W) : R (E a)=(E).symm (R a) :=
  reflection_action L sigma phi d n lam z hgraph e he
    ⟨E,frobenius_mem L sigma phi d n lam z hgraph e he⟩ a

def indexReflection (M : Type*) [Field M] (s ph : MulAut Mˣ) (dd nn : ℕ)
    [Finite (fixedTorus ph dd)] (la : ScalarLabels M ph dd nn) (zz : Mˣ)
    (hg : ∀x,weight M ph dd nn la (zz*x⁻¹)=weight M ph dd nn la x)
    (ee : Equiv.Perm (Index M ph dd nn la))
    (hee : ∀i j,sourceWeights M ph dd nn la zz hg (ee i)=sourceWeights M ph dd nn la zz hg (ee j) ↔
      sourceWeights M ph dd nn la zz hg i=sourceWeights M ph dd nn la zz hg j) :
    Equiv.Perm (Index M ph dd nn la) :=
  WeightBlockReflectionLiftR7.lift _ (sourceWeights M ph dd nn la zz hg) ee hee
    (reflection M s ph dd nn la zz hg ee hee)
    (reflection_frobenius M s ph dd nn la zz hg ee hee)
    (reflection_has_lift M s ph dd nn la zz hg ee hee)

local notation "r" => indexReflection L sigma phi d n lam z hgraph e he

theorem index_weight (i : S) : weightPoint S W (r i)=R (weightPoint S W i) :=
  WeightBlockReflectionLiftR7.lift_weight S W e he R
    (reflection_frobenius L sigma phi d n lam z hgraph e he)
    (reflection_has_lift L sigma phi d n lam z hgraph e he) i

theorem index_conjugates : r*e*r⁻¹=e⁻¹ :=
  WeightBlockReflectionLiftR7.lift_conjugates S W e he R
    (reflection_frobenius L sigma phi d n lam z hgraph e he)
    (reflection_has_lift L sigma phi d n lam z hgraph e he)

theorem index_fibers (i j : S) : W (r i)=W (r j) ↔ W i=W j :=
  WeightBlockReflectionLiftR7.lift_fibers S W e he R
    (reflection_frobenius L sigma phi d n lam z hgraph e he)
    (reflection_has_lift L sigma phi d n lam z hgraph e he) i j

theorem index_weight_symm (i : S) : R (weightPoint S W ((r).symm i))=weightPoint S W i := by
  rw [←index_weight,Equiv.apply_symm_apply]

theorem error_weight (u : Equiv.Perm S) (hu : ∀i j,W (u i)=W (u j) ↔ W i=W j)
    (hmem : weightPermutation S W u hu∈blockGroup L sigma phi d n lam z hgraph e he)
    (i : S) : W ((u⁻¹*r*u⁻¹*r⁻¹) i)=W i := by
  let b : blockGroup L sigma phi d n lam z hgraph e he := ⟨weightPermutation S W u hu,hmem⟩
  have hb (a : Weight W) : R ((weightPermutation S W u hu).symm a)=
      weightPermutation S W u hu (R a) := by
    simpa only [b,Subgroup.coe_inv,Equiv.Perm.inv_def,Equiv.symm_symm] using
      reflection_action L sigma phi d n lam z hgraph e he b⁻¹ a
  have hp : weightPoint S W ((u⁻¹*r*u⁻¹*r⁻¹) i)=weightPoint S W i := by
    change weightPoint S W (u.symm (r (u.symm ((r).symm i))))=weightPoint S W i
    rw [weightPoint_inverse S W u hu,index_weight,weightPoint_inverse S W u hu,hb,
      index_weight_symm,Equiv.symm_apply_apply]
  exact congrArg Subtype.val hp

theorem affine_error_weight (a : MulAut Lˣ) (ha : a∈linearParts L sigma) (c : Lˣ)
    (hc : ∀x,weight L phi d n lam (c*a x)=weight L phi d n lam x)
    (hce : Commute (indexAction L phi d n lam a c hc) e) (i : S) :
    W (((indexAction L phi d n lam a c hc)⁻¹*r*
      (indexAction L phi d n lam a c hc)⁻¹*r⁻¹) i)=W i :=
  error_weight L sigma phi d n lam z hgraph e he _
    (weight_fibers L phi d n lam a c hc z hgraph)
    (affine_mem L sigma phi d n lam z hgraph e he a ha c hc hce) i

end Feit.ScalarLabelSimultaneousIndexReflectionR7
