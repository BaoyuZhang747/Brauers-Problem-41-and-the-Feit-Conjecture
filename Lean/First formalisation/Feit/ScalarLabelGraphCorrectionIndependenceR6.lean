import Feit.ScalarLabelAllGraphCocharacterR6

/-! Every scalar graph correction induces the SAME involution on original full
scalar orbits. Thus it reverses the already chosen all-pair weights, fixes the
same actual cocharacter and preserves its positive weighted subgroup. Literal
full-projective-centralizer inner corrections may also be included. No radical,
rational-descent or arbitrary-automorphism identification is asserted. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelGraphCorrectionIndependenceR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelGraphPermutationR6 ScalarLabelGraphOrbitQuotientR6
open ScalarLabelAllGraphWeightsR6 ScalarLabelAllGraphCocharacterR6
open WeightedScalarStabilizerR6 FullProjectiveCentralizerR6

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n) (z : Lˣ)
  (hgraph : ∀x,weight L phi d n lam (z*x⁻¹)=weight L phi d n lam x)
  (z' : Lˣ) (hgraph' : ∀x,weight L phi d n lam (z'*x⁻¹)=weight L phi d n lam x)
include hgraph hgraph'

theorem scalarRatio_mem : z'*z⁻¹∈stabilizer (weight L phi d n lam) := by
  intro x
  have hh := (hgraph' (z*x⁻¹)).trans (hgraph x)
  simpa [mul_comm,mul_left_comm,mul_assoc] using hh

theorem orbit_permutation_eq (i : Index L phi d n lam) :
    orbitClass L phi d n lam (permutation L phi d n lam z' hgraph' i)=
      orbitClass L phi d n lam (permutation L phi d n lam z hgraph i) := by
  apply Eq.symm
  apply orbitClass_eq_of_scalar L phi d n lam (z'*z⁻¹)
    (scalarRatio_mem L phi d n lam z hgraph z' hgraph')
  simp only [permutation_eigenvalue]
  group

theorem quotient_graph_eq : graph L phi d n lam z' hgraph'=graph L phi d n lam z hgraph := by
  apply Equiv.ext
  intro y
  induction y using Quotient.inductionOn with
  | h i =>
    change orbitClass L phi d n lam (permutation L phi d n lam z' hgraph' i)=
      orbitClass L phi d n lam (permutation L phi d n lam z hgraph i)
    exact orbit_permutation_eq L phi d n lam z hgraph z' hgraph' i

theorem all_weights_eq : sourceWeights L phi d n lam z' hgraph'=sourceWeights L phi d n lam z hgraph := by
  funext i
  unfold sourceWeights
  rw [quotient_graph_eq L phi d n lam z hgraph z' hgraph']

theorem same_weights_reverse (i : Index L phi d n lam) :
    sourceWeights L phi d n lam z hgraph (permutation L phi d n lam z' hgraph' i)=
      -sourceWeights L phi d n lam z hgraph i := by
  calc
    _=sourceWeights L phi d n lam z hgraph (permutation L phi d n lam z hgraph i) := by
      unfold sourceWeights
      rw [orbit_permutation_eq L phi d n lam z hgraph z' hgraph']
    _=_ := sourceWeights_reverse L phi d n lam z hgraph i

theorem same_coordinates_fixed (A : Type*) [CommRing A] :
    SpecialLinearCorrectedGraphR6.corrected (Index L phi d n lam) (LaurentPolynomial A)
      (permutation L phi d n lam z' hgraph') (coordinates L phi d n lam z hgraph A)=
        coordinates L phi d n lam z hgraph A :=
  SpecialLinearCorrectedGraphR6.corrected_coordinates _ A _ _
    (same_weights_reverse L phi d n lam z hgraph z' hgraph') _

theorem same_inner_corrected_point (A : Type*) [CommRing A] (f : L →+* A)
    (g : fullCentralizer L (Index L phi d n lam) (ScalarLabelProjectiveCentralizerR6.matrix L phi d n lam))
    (t : Aˣ) :
    GeneralLinearGroup.map f g.val * GeneralLinearCorrectedGraphR6.corrected _ A
      (permutation L phi d n lam z' hgraph')
        (GeneralLinearCocharacterPointsR6.pointCocharacter _ (sourceWeights L phi d n lam z hgraph) A t) *
          (GeneralLinearGroup.map f g.val)⁻¹=
      GeneralLinearCocharacterPointsR6.pointCocharacter _ (sourceWeights L phi d n lam z hgraph) A t := by
  rw [GeneralLinearCorrectedGraphR6.corrected_point _ A _ _
    (same_weights_reverse L phi d n lam z hgraph z' hgraph')]
  rw [fullCentralizer_commutes_base L phi d n lam z hgraph A f g t]
  simp [mul_assoc]

theorem same_inner_corrected_positive (r : ℤ) (hr : 0<r)
    (c : fullCentralizer L (Index L phi d n lam) (ScalarLabelProjectiveCentralizerR6.matrix L phi d n lam))
    (g : GeneralLinearGroup (Index L phi d n lam) L)
    (hg : g∈WeightedUnipotentSubgroupsR2.unitSubgroup L (sourceWeights L phi d n lam z hgraph) r hr) :
    c.val*GeneralLinearCorrectedGraphR6.corrected _ L (permutation L phi d n lam z' hgraph') g*c.val⁻¹∈
      WeightedUnipotentSubgroupsR2.unitSubgroup L (sourceWeights L phi d n lam z hgraph) r hr :=
  CorrectedGraphUnipotentR6.inner_corrected_unipotent _ L _ _
    (same_weights_reverse L phi d n lam z hgraph z' hgraph') r hr
    ⟨c.val,fullCentralizer_le L phi d n lam z hgraph c.property⟩ g hg

end Feit.ScalarLabelGraphCorrectionIndependenceR6
