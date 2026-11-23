import Feit.ScalarLabelGraphOrbitQuotientR6
import Feit.FiniteInvolutionSeparatingWeightsR6

/-! Distinct opposite weights on EVERY exchanged full scalar orbit of the
original scalar-label support, with zero precisely on fixed orbits. The
original projective centralizer is contained in the resulting literal
universal centralizer. No rational descent or geometric Levi assertion. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelAllGraphWeightsR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelGraphOrbitQuotientR6 WeightedScalarStabilizerR6
open ProjectiveDiagonalCentralizerR6 FullProjectiveCentralizerR6

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n)
local instance orbitFintype : Fintype (Orbit L phi d n lam) := Fintype.ofFinite _
variable (z : Lˣ)
  (hgraph : ∀x : Lˣ,weight L phi d n lam (z*x⁻¹)=weight L phi d n lam x)
include hgraph

def sourceWeights (i : Index L phi d n lam) : ℤ :=
  FiniteInvolutionSeparatingWeightsR6.weights (Orbit L phi d n lam)
    (graph L phi d n lam z hgraph) (orbitClass L phi d n lam i)

theorem sourceWeights_reverse (i : Index L phi d n lam) :
    sourceWeights L phi d n lam z hgraph
      (ScalarLabelGraphPermutationR6.permutation L phi d n lam z hgraph i)=
        -sourceWeights L phi d n lam z hgraph i := by
  unfold sourceWeights
  rw [← graph_class]
  exact FiniteInvolutionSeparatingWeightsR6.weights_reverse _ _
    (graph_involutive L phi d n lam z hgraph) _

theorem sourceWeights_sum : ∑i,sourceWeights L phi d n lam z hgraph i=0 :=
  GeneralLinearCorrectedGraphR6.weights_sum _ _
    (ScalarLabelGraphPermutationR6.permutation L phi d n lam z hgraph)
    (sourceWeights_reverse L phi d n lam z hgraph)

theorem sourceWeights_zero_iff (i : Index L phi d n lam) :
    sourceWeights L phi d n lam z hgraph i=0 ↔
      (eigenvalue L phi d n lam i)⁻¹*(z*(eigenvalue L phi d n lam i)⁻¹)∈
        stabilizer (weight L phi d n lam) := by
  unfold sourceWeights
  rw [FiniteInvolutionSeparatingWeightsR6.weights_zero_iff,graph_fixed_class_iff]

theorem sourceWeights_eq_iff (i j : Index L phi d n lam) :
    sourceWeights L phi d n lam z hgraph i=sourceWeights L phi d n lam z hgraph j ↔
      (eigenvalue L phi d n lam i)⁻¹*eigenvalue L phi d n lam j∈stabilizer (weight L phi d n lam) ∨
        ((eigenvalue L phi d n lam i)⁻¹*(z*(eigenvalue L phi d n lam i)⁻¹)∈stabilizer (weight L phi d n lam) ∧
         (eigenvalue L phi d n lam j)⁻¹*(z*(eigenvalue L phi d n lam j)⁻¹)∈stabilizer (weight L phi d n lam)) := by
  unfold sourceWeights
  rw [FiniteInvolutionSeparatingWeightsR6.weights_eq_iff,orbitClass_eq_iff,
    graph_fixed_class_iff,graph_fixed_class_iff]

theorem fullCentralizer_le :
    fullCentralizer L (Index L phi d n lam) (ScalarLabelProjectiveCentralizerR6.matrix L phi d n lam) ≤
      GeneralLinearWeightCentralizerR6.centralizer (Index L phi d n lam)
        (sourceWeights L phi d n lam z hgraph) L := by
  intro g hg
  apply (GeneralLinearWeightCentralizerR6.mem_centralizer _ _ _ g).mpr
  intro i j hij
  by_contra hn
  obtain ⟨c,hc⟩ := (mem_fullCentralizer_iff L (Index L phi d n lam) _ g).mp hg
  have hH := scalar_mem_stabilizer L (Index L phi d n lam)
    (eigenvalue L phi d n lam) g c hc
  rw [multiplicity_fun_eq] at hH
  have he := (twisted_commutes_iff L (Index L phi d n lam)
    (eigenvalue L phi d n lam) g c).mp hc i j hn
  apply hij
  unfold sourceWeights
  rw [orbitClass_eq_of_scalar L phi d n lam c hH i j he]

theorem fibers_commuting (tau : Equiv.Perm (Orbit L phi d n lam))
    (hcomm : Function.Commute (graph L phi d n lam z hgraph) tau)
    (i j : Index L phi d n lam) :
    FiniteInvolutionSeparatingWeightsR6.weights (Orbit L phi d n lam)
      (graph L phi d n lam z hgraph) (tau (orbitClass L phi d n lam i))=
    FiniteInvolutionSeparatingWeightsR6.weights (Orbit L phi d n lam)
      (graph L phi d n lam z hgraph) (tau (orbitClass L phi d n lam j)) ↔
        sourceWeights L phi d n lam z hgraph i=sourceWeights L phi d n lam z hgraph j :=
  FiniteInvolutionSeparatingWeightsR6.fibers_commuting _ _ tau hcomm _ _

end Feit.ScalarLabelAllGraphWeightsR6
