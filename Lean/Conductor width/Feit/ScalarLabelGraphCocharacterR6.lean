import Feit.ScalarLabelGraphPermutationR6
import Feit.ScalarGraphOrbitWeightsR6
import Feit.SpecialLinearCorrectedGraphR6
import Feit.CorrectedGraphUnipotentR6

/-! An exchanged pair of full scalar-stabilizer orbits defines an actual
balanced cocharacter on the ORIGINAL scalar-label matrix index. It is fixed
by the constructed corrected graph action and commutes with the original full
projective-centralizer preimage. No rational descent or geometric Levi claim. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelGraphCocharacterR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open ScalarLabelProjectiveCentralizerR6 ProjectiveDiagonalCentralizerR6
open FullProjectiveCentralizerR6 WeightedScalarStabilizerR6

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n) (z a : Lˣ)

def sourceWeights (i : Index L phi d n lam) : ℤ :=
  ScalarGraphOrbitWeightsR6.weights (stabilizer (weight L phi d n lam)) z a
    (eigenvalue L phi d n lam i)

theorem fullCentralizer_le :
    fullCentralizer L (Index L phi d n lam) (ScalarLabelProjectiveCentralizerR6.matrix L phi d n lam) ≤
      GeneralLinearWeightCentralizerR6.centralizer (Index L phi d n lam)
        (sourceWeights L phi d n lam z a) L := by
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
  rw [he,ScalarGraphOrbitWeightsR6.scalar_weights _ z a c hH]

theorem fullCentralizer_commutes_base (A : Type*) [CommRing A] (f : L →+* A)
    (g : fullCentralizer L (Index L phi d n lam)
      (ScalarLabelProjectiveCentralizerR6.matrix L phi d n lam)) (t : Aˣ) :
    GeneralLinearGroup.map f g.val * GeneralLinearCocharacterPointsR6.pointCocharacter
      (Index L phi d n lam) (sourceWeights L phi d n lam z a) A t =
        GeneralLinearCocharacterPointsR6.pointCocharacter (Index L phi d n lam)
          (sourceWeights L phi d n lam z a) A t * GeneralLinearGroup.map f g.val :=
  GeneralLinearCocharacterPointsR6.commutes_of_mem _ _ _
    (GeneralLinearWeightCentralizerR6.map _ _ f
      ⟨g.val,fullCentralizer_le L phi d n lam z a g.property⟩) t

variable (hgraph : ∀x : Lˣ,weight L phi d n lam (z*x⁻¹)=weight L phi d n lam x)
include hgraph

theorem sourceWeights_reverse (i : Index L phi d n lam) :
    sourceWeights L phi d n lam z a
      (ScalarLabelGraphPermutationR6.permutation L phi d n lam z hgraph i)=
        -sourceWeights L phi d n lam z a i := by
  unfold sourceWeights
  rw [ScalarLabelGraphPermutationR6.permutation_eigenvalue,
    ScalarGraphOrbitWeightsR6.graph_weights]

theorem sourceWeights_sum : ∑i,sourceWeights L phi d n lam z a i=0 :=
  GeneralLinearCorrectedGraphR6.weights_sum _ _
    (ScalarLabelGraphPermutationR6.permutation L phi d n lam z hgraph)
    (sourceWeights_reverse L phi d n lam z a hgraph)

def coordinates (A : Type*) [CommRing A] :
    SpecialLinearGroup (Index L phi d n lam) (LaurentPolynomial A) :=
  SpecialLinearLaurentCentralizerR6.coordinates _ (sourceWeights L phi d n lam z a) A
    (sourceWeights_sum L phi d n lam z a hgraph)

theorem coordinates_matrix (A : Type*) [CommRing A] :
    (coordinates L phi d n lam z a hgraph A).val=
      Matrix.diagonal (fun i => LaurentPolynomial.T (sourceWeights L phi d n lam z a i)) := rfl

theorem graph_fixes_coordinates (A : Type*) [CommRing A] :
    SpecialLinearCorrectedGraphR6.corrected (Index L phi d n lam) (LaurentPolynomial A)
      (ScalarLabelGraphPermutationR6.permutation L phi d n lam z hgraph)
        (coordinates L phi d n lam z a hgraph A)=coordinates L phi d n lam z a hgraph A :=
  SpecialLinearCorrectedGraphR6.corrected_coordinates _ A _ _
    (sourceWeights_reverse L phi d n lam z a hgraph) _

theorem graph_preserves_centralizer (A : Type*) [CommRing A]
    (g : GeneralLinearGroup (Index L phi d n lam) A) :
    GeneralLinearCorrectedGraphR6.corrected _ A
      (ScalarLabelGraphPermutationR6.permutation L phi d n lam z hgraph) g∈
      GeneralLinearWeightCentralizerR6.centralizer _ (sourceWeights L phi d n lam z a) A ↔
        g∈GeneralLinearWeightCentralizerR6.centralizer _ (sourceWeights L phi d n lam z a) A :=
  GeneralLinearCorrectedGraphR6.corrected_mem _ A _ _
    (sourceWeights_reverse L phi d n lam z a hgraph) g

theorem graph_preserves_positive (r : ℤ) (hr : 0<r)
    (g : GeneralLinearGroup (Index L phi d n lam) L) :
    GeneralLinearCorrectedGraphR6.corrected _ L
      (ScalarLabelGraphPermutationR6.permutation L phi d n lam z hgraph) g∈
      WeightedUnipotentSubgroupsR2.unitSubgroup L (sourceWeights L phi d n lam z a) r hr ↔
        g∈WeightedUnipotentSubgroupsR2.unitSubgroup L (sourceWeights L phi d n lam z a) r hr :=
  CorrectedGraphUnipotentR6.corrected_mem _ L _ _
    (sourceWeights_reverse L phi d n lam z a hgraph) r hr g

theorem weights_at_actual_pair (i : Index L phi d n lam)
    (hi : eigenvalue L phi d n lam i=a)
    (hne : a⁻¹*(z*a⁻¹)∉stabilizer (weight L phi d n lam)) :
    sourceWeights L phi d n lam z a i=1 ∧
      sourceWeights L phi d n lam z a
        (ScalarLabelGraphPermutationR6.permutation L phi d n lam z hgraph i)= -1 := by
  have hfirst : sourceWeights L phi d n lam z a i=1 := by
    unfold sourceWeights
    rw [hi]
    exact ScalarGraphOrbitWeightsR6.weight_at_first _ z a hne
  exact ⟨hfirst,by rw [sourceWeights_reverse,hfirst]⟩

end Feit.ScalarLabelGraphCocharacterR6
