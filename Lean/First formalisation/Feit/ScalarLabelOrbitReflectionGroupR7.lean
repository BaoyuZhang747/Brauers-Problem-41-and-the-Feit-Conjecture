import Feit.ScalarLabelReflectionGroupR7
import Feit.ScalarLabelOrbitSemilinearR6
import Feit.WeightCommutingLiftGroupR7

/-! The actual abelian block group for the separate ALL-ORBIT source weights.
Every full scalar-stabilizer orbit remains a distinct block; no graph scalar
or all-pair weight is selected. Commuting original affine index lifts and
actual Frobenius return holonomy are retained. -/
noncomputable section
open scoped Classical IsMulCommutative
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelOrbitReflectionGroupR7
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelOrbitWeightsR6 ScalarLabelAffineOrbitActionR6 ScalarLabelOrbitSemilinearR6
open ScalarLabelGraphOrbitQuotientR6
open ScalarLabelCommutingBlockActionsR7 WeightCommutingLiftGroupR7
open WeightFiberPermutationR6 WeightedZeroGradeBlocksR3

variable (L : Type*) [Field L] (sigma : MulAut Lˣ)

open ScalarLabelReflectionGroupR7 (linearParts linearParts_commute power_mem inversion_mem)

variable (phi : MulAut Lˣ) (d n : ℕ) [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n)
local instance orbitFintype : Fintype (Orbit L phi d n lam) := Fintype.ofFinite _
local notation "S" => Index L phi d n lam
local notation "W" => sourceWeights L phi d n lam
variable (e : Equiv.Perm (Index L phi d n lam))
  (he : ∀i j,sourceWeights L phi d n lam (e i)=sourceWeights L phi d n lam (e j) ↔
    sourceWeights L phi d n lam i=sourceWeights L phi d n lam j)
local notation "E" => weightPermutation S W e he

theorem orbit_blocks_commute (a b : MulAut Lˣ) (c c₂ : Lˣ)
    (hc : ∀x,weight L phi d n lam (c*a x)=weight L phi d n lam x)
    (hd : ∀x,weight L phi d n lam (c₂*b x)=weight L phi d n lam x)
    (hab : Commute a b) :
    Commute (weightPermutation S W (indexAction L phi d n lam a c hc)
      (affine_fibers L phi d n lam a c hc))
      (weightPermutation S W (indexAction L phi d n lam b c₂ hd)
        (affine_fibers L phi d n lam b c₂ hd)) := by
  apply weightPermutation_commute
  intro i
  apply (FiniteQuotientBalancedWeightsR6.weights_eq_iff S (Orbit L phi d n lam)
    (orbitClass L phi d n lam) _ _).mpr
  have ho := congrArg (fun u : Equiv.Perm (Orbit L phi d n lam) => u (orbitClass L phi d n lam i))
    (orbit_commute L phi d n lam a b c c₂ hc hd hab).eq
  change orbitAction L phi d n lam a c hc
    (orbitAction L phi d n lam b c₂ hd (orbitClass L phi d n lam i))=
    orbitAction L phi d n lam b c₂ hd
      (orbitAction L phi d n lam a c hc (orbitClass L phi d n lam i)) at ho
  rw [orbitAction_class,orbitAction_class,orbitAction_class,orbitAction_class] at ho
  exact ho

def generators (M : Type*) [Field M] (s ph : MulAut Mˣ) (dd nn : ℕ)
    [Finite (fixedTorus ph dd)] (la : ScalarLabels M ph dd nn)
    (ee : Equiv.Perm (Index M ph dd nn la))
    (hee : ∀i j,sourceWeights M ph dd nn la (ee i)=sourceWeights M ph dd nn la (ee j) ↔
      sourceWeights M ph dd nn la i=sourceWeights M ph dd nn la j) :
    Set (Equiv.Perm (Weight (sourceWeights M ph dd nn la))) :=
  {v | v=weightPermutation _ (sourceWeights M ph dd nn la) ee hee ∨
  ∃ a : MulAut Mˣ, a∈linearParts M s ∧ ∃ c : Mˣ,
  ∃ hc : ∀x,weight M ph dd nn la (c*a x)=weight M ph dd nn la x,
  Commute (indexAction M ph dd nn la a c hc) ee ∧
  v=weightPermutation _ (sourceWeights M ph dd nn la) (indexAction M ph dd nn la a c hc)
    (affine_fibers M ph dd nn la a c hc)}

theorem generators_commute (u : Equiv.Perm (Weight W)) (hu : u∈generators L sigma phi d n lam e he)
    (v : Equiv.Perm (Weight W)) (hv : v∈generators L sigma phi d n lam e he) : Commute u v := by
  rcases hu with rfl|⟨a,ha,c,hc,hce,rfl⟩
  · rcases hv with rfl|⟨b,hb,c₂,hd,hde,rfl⟩
    · exact Commute.refl _
    · apply weightPermutation_commute
      intro i
      exact congrArg W (congrArg (fun p : Equiv.Perm S => p i) hde.eq.symm)
  · rcases hv with rfl|⟨b,hb,c₂,hd,hde,rfl⟩
    · apply weightPermutation_commute
      intro i
      exact congrArg W (congrArg (fun p : Equiv.Perm S => p i) hce.eq)
    · exact orbit_blocks_commute L phi d n lam a b c c₂ hc hd
        (linearParts_commute L sigma a b ha hb)

def blockGroup (M : Type*) [Field M] (s ph : MulAut Mˣ) (dd nn : ℕ)
    [Finite (fixedTorus ph dd)] (la : ScalarLabels M ph dd nn)
    (ee : Equiv.Perm (Index M ph dd nn la))
    (hee : ∀i j,sourceWeights M ph dd nn la (ee i)=sourceWeights M ph dd nn la (ee j) ↔
      sourceWeights M ph dd nn la i=sourceWeights M ph dd nn la j) :
    Subgroup (Equiv.Perm (Weight (sourceWeights M ph dd nn la))) :=
  Subgroup.closure (generators M s ph dd nn la ee hee)

local instance blockGroup_commutative : IsMulCommutative (blockGroup L sigma phi d n lam e he) :=
  Subgroup.isMulCommutative_closure (fun u hu v hv =>
    (generators_commute L sigma phi d n lam e he u hu v hv).eq)

theorem blockGroup_liftable : blockGroup L sigma phi d n lam e he≤liftableBlocks S W e := by
  apply (Subgroup.closure_le _).mpr
  intro v hv
  rcases hv with rfl|⟨a,ha,c,hc,hce,rfl⟩
  · exact ⟨⟨e,he,Commute.refl e⟩,rfl⟩
  · exact ⟨⟨indexAction L phi d n lam a c hc,
      affine_fibers L phi d n lam a c hc,hce⟩,rfl⟩

def reflection (M : Type*) [Field M] (s ph : MulAut Mˣ) (dd nn : ℕ)
    [Finite (fixedTorus ph dd)] (la : ScalarLabels M ph dd nn)
    (ee : Equiv.Perm (Index M ph dd nn la))
    (hee : ∀i j,sourceWeights M ph dd nn la (ee i)=sourceWeights M ph dd nn la (ee j) ↔
      sourceWeights M ph dd nn la i=sourceWeights M ph dd nn la j) :
    Equiv.Perm (Weight (sourceWeights M ph dd nn la)) := by
  letI := blockGroup_commutative M s ph dd nn la ee hee
  exact blockReflection _ (sourceWeights M ph dd nn la) (blockGroup M s ph dd nn la ee hee)

theorem reflection_involutive : Function.Involutive (reflection L sigma phi d n lam e he) :=
  blockReflection_involutive S W (blockGroup L sigma phi d n lam e he)

theorem reflection_action (b : blockGroup L sigma phi d n lam e he) (a : Weight W) :
    reflection L sigma phi d n lam e he (b.val a)=
      b.val.symm (reflection L sigma phi d n lam e he a) :=
  blockReflection_action S W (blockGroup L sigma phi d n lam e he) b a

theorem reflection_has_lift (a : Weight W) :
    ∃u : indexGroup S W e,projection S W e u a=reflection L sigma phi d n lam e he a :=
  blockReflection_has_lift S W e (blockGroup L sigma phi d n lam e he)
    (blockGroup_liftable L sigma phi d n lam e he) a

theorem frobenius_mem : E∈blockGroup L sigma phi d n lam e he :=
  Subgroup.subset_closure (Or.inl rfl)

theorem affine_mem (a : MulAut Lˣ) (ha : a∈linearParts L sigma) (c : Lˣ)
    (hc : ∀x,weight L phi d n lam (c*a x)=weight L phi d n lam x)
    (hce : Commute (indexAction L phi d n lam a c hc) e) :
    weightPermutation S W (indexAction L phi d n lam a c hc)
      (affine_fibers L phi d n lam a c hc)∈blockGroup L sigma phi d n lam e he :=
  Subgroup.subset_closure (Or.inr ⟨a,ha,c,hc,hce,rfl⟩)

end Feit.ScalarLabelOrbitReflectionGroupR7
