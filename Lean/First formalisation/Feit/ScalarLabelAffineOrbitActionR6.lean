import Feit.WeightedAffineGraphActionsR6
import Feit.ScalarLabelWeightEquivalenceR6
import Feit.ScalarLabelAllGraphWeightsR6

/-! Actual corrected multiplicative field action on the original index and
its full scalar-orbit quotient. Quotient commutation with graph is derived
from the two literal multiplicity invariances, not assumed. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelAffineOrbitActionR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelGraphOrbitQuotientR6 ScalarLabelAllGraphWeightsR6
open WeightedScalarStabilizerR6 WeightedAffineGraphActionsR6

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n) (sigma : MulAut Lˣ) (c : Lˣ)
  (hfield : ∀x,weight L phi d n lam (c*sigma x)=weight L phi d n lam x)
include hfield
local instance orbitFintype : Fintype (Orbit L phi d n lam) := Fintype.ofFinite _

def indexAction : Equiv.Perm (Index L phi d n lam) :=
  ScalarLabelWeightEquivalenceR6.indexEquiv L phi d n lam (affine sigma c) hfield

theorem indexAction_eigenvalue (i : Index L phi d n lam) :
    eigenvalue L phi d n lam (indexAction L phi d n lam sigma c hfield i)=
      affine sigma c (eigenvalue L phi d n lam i) := rfl

theorem index_rel (i j : Index L phi d n lam) :
    (orbitSetoid L phi d n lam).r
      (indexAction L phi d n lam sigma c hfield i) (indexAction L phi d n lam sigma c hfield j) ↔
        (orbitSetoid L phi d n lam).r i j :=
  affine_rel_iff (weight L phi d n lam) sigma c hfield
    (eigenvalue L phi d n lam i) (eigenvalue L phi d n lam j)

def orbitMap : Orbit L phi d n lam → Orbit L phi d n lam :=
  Quotient.map (indexAction L phi d n lam sigma c hfield)
    (fun i j hij => (index_rel L phi d n lam sigma c hfield i j).mpr hij)

def orbitInverse : Orbit L phi d n lam → Orbit L phi d n lam :=
  Quotient.map (indexAction L phi d n lam sigma c hfield).symm (by
    intro i j hij
    apply (index_rel L phi d n lam sigma c hfield
      ((indexAction L phi d n lam sigma c hfield).symm i)
      ((indexAction L phi d n lam sigma c hfield).symm j)).mp
    simpa only [Equiv.apply_symm_apply] using hij)

def orbitAction : Equiv.Perm (Orbit L phi d n lam) where
  toFun := orbitMap L phi d n lam sigma c hfield
  invFun := orbitInverse L phi d n lam sigma c hfield
  left_inv y := by
    induction y using Quotient.inductionOn with
    | h i =>
      exact congrArg (Quotient.mk _)
        ((indexAction L phi d n lam sigma c hfield).symm_apply_apply i)
  right_inv y := by
    induction y using Quotient.inductionOn with
    | h i =>
      exact congrArg (Quotient.mk _)
        ((indexAction L phi d n lam sigma c hfield).apply_symm_apply i)

theorem orbitAction_class (i : Index L phi d n lam) :
    orbitAction L phi d n lam sigma c hfield (orbitClass L phi d n lam i)=
      orbitClass L phi d n lam (indexAction L phi d n lam sigma c hfield i) := rfl

variable (z : Lˣ)
  (hgraph : ∀x,weight L phi d n lam (z*x⁻¹)=weight L phi d n lam x)
include hgraph

theorem graph_commute : Function.Commute (graph L phi d n lam z hgraph)
    (orbitAction L phi d n lam sigma c hfield) := by
  intro y
  induction y using Quotient.inductionOn with
  | h i =>
    change graph L phi d n lam z hgraph
      (orbitAction L phi d n lam sigma c hfield (orbitClass L phi d n lam i))=
        orbitAction L phi d n lam sigma c hfield
          (graph L phi d n lam z hgraph (orbitClass L phi d n lam i))
    rw [orbitAction_class,graph_class,graph_class,orbitAction_class]
    symm
    apply (orbitClass_eq_iff L phi d n lam _ _).mpr
    simp only [indexAction_eigenvalue,ScalarLabelGraphPermutationR6.permutation_eigenvalue]
    exact graph_affine_rel (weight L phi d n lam) sigma c hfield z hgraph _

theorem weight_fibers (i j : Index L phi d n lam) :
    sourceWeights L phi d n lam z hgraph (indexAction L phi d n lam sigma c hfield i)=
      sourceWeights L phi d n lam z hgraph (indexAction L phi d n lam sigma c hfield j) ↔
        sourceWeights L phi d n lam z hgraph i=sourceWeights L phi d n lam z hgraph j := by
  unfold sourceWeights
  rw [← orbitAction_class,← orbitAction_class]
  exact FiniteInvolutionSeparatingWeightsR6.fibers_commuting _ _ _
    (graph_commute L phi d n lam sigma c hfield z hgraph) _ _

end Feit.ScalarLabelAffineOrbitActionR6
