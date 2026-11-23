import Feit.ScalarLabelAllGraphWeightsR6
import Feit.ScalarLabelGraphProperR6

/-! The actual original SL Laurent cocharacter with separated weights on
all exchanged scalar orbits. The graph and literal full-projective-centralizer
inner corrections fix it; actual positive weighted subgroups are preserved.
No field descent or identification with a geometric Levi or radical. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelAllGraphCocharacterR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelAllGraphWeightsR6 WeightedScalarStabilizerR6
open FullProjectiveCentralizerR6 MatrixPermutationConjugationR3

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n) (z : Lˣ)
  (hgraph : ∀x : Lˣ,weight L phi d n lam (z*x⁻¹)=weight L phi d n lam x)
include hgraph

def coordinates (A : Type*) [CommRing A] :
    SpecialLinearGroup (Index L phi d n lam) (LaurentPolynomial A) :=
  SpecialLinearLaurentCentralizerR6.coordinates _ (sourceWeights L phi d n lam z hgraph) A
    (sourceWeights_sum L phi d n lam z hgraph)

theorem coordinates_matrix (A : Type*) [CommRing A] :
    (coordinates L phi d n lam z hgraph A).val=
      Matrix.diagonal (fun i => LaurentPolynomial.T (sourceWeights L phi d n lam z hgraph i)) := rfl

theorem graph_fixes_coordinates (A : Type*) [CommRing A] :
    SpecialLinearCorrectedGraphR6.corrected (Index L phi d n lam) (LaurentPolynomial A)
      (ScalarLabelGraphPermutationR6.permutation L phi d n lam z hgraph)
        (coordinates L phi d n lam z hgraph A)=coordinates L phi d n lam z hgraph A :=
  SpecialLinearCorrectedGraphR6.corrected_coordinates _ A _ _
    (sourceWeights_reverse L phi d n lam z hgraph) _

theorem fullCentralizer_commutes_base (A : Type*) [CommRing A] (f : L →+* A)
    (g : fullCentralizer L (Index L phi d n lam)
      (ScalarLabelProjectiveCentralizerR6.matrix L phi d n lam)) (t : Aˣ) :
    GeneralLinearGroup.map f g.val * GeneralLinearCocharacterPointsR6.pointCocharacter
      (Index L phi d n lam) (sourceWeights L phi d n lam z hgraph) A t =
        GeneralLinearCocharacterPointsR6.pointCocharacter (Index L phi d n lam)
          (sourceWeights L phi d n lam z hgraph) A t * GeneralLinearGroup.map f g.val :=
  GeneralLinearCocharacterPointsR6.commutes_of_mem _ _ _
    (GeneralLinearWeightCentralizerR6.map _ _ f
      ⟨g.val,fullCentralizer_le L phi d n lam z hgraph g.property⟩) t

theorem inner_corrected_point (A : Type*) [CommRing A] (f : L →+* A)
    (g : fullCentralizer L (Index L phi d n lam)
      (ScalarLabelProjectiveCentralizerR6.matrix L phi d n lam)) (t : Aˣ) :
    GeneralLinearGroup.map f g.val *
      GeneralLinearCorrectedGraphR6.corrected _ A
        (ScalarLabelGraphPermutationR6.permutation L phi d n lam z hgraph)
        (GeneralLinearCocharacterPointsR6.pointCocharacter _ (sourceWeights L phi d n lam z hgraph) A t) *
      (GeneralLinearGroup.map f g.val)⁻¹=
        GeneralLinearCocharacterPointsR6.pointCocharacter _ (sourceWeights L phi d n lam z hgraph) A t := by
  rw [GeneralLinearCorrectedGraphR6.corrected_point _ A _ _
    (sourceWeights_reverse L phi d n lam z hgraph)]
  rw [fullCentralizer_commutes_base L phi d n lam z hgraph A f g t]
  simp [mul_assoc]

theorem graph_preserves_centralizer (A : Type*) [CommRing A]
    (g : GeneralLinearGroup (Index L phi d n lam) A) :
    GeneralLinearCorrectedGraphR6.corrected _ A
      (ScalarLabelGraphPermutationR6.permutation L phi d n lam z hgraph) g∈
      GeneralLinearWeightCentralizerR6.centralizer _ (sourceWeights L phi d n lam z hgraph) A ↔
        g∈GeneralLinearWeightCentralizerR6.centralizer _ (sourceWeights L phi d n lam z hgraph) A :=
  GeneralLinearCorrectedGraphR6.corrected_mem _ A _ _
    (sourceWeights_reverse L phi d n lam z hgraph) g

theorem inner_corrected_positive (r : ℤ) (hr : 0<r)
    (c : fullCentralizer L (Index L phi d n lam)
      (ScalarLabelProjectiveCentralizerR6.matrix L phi d n lam))
    (g : GeneralLinearGroup (Index L phi d n lam) L)
    (hg : g∈WeightedUnipotentSubgroupsR2.unitSubgroup L (sourceWeights L phi d n lam z hgraph) r hr) :
    c.val * GeneralLinearCorrectedGraphR6.corrected _ L
      (ScalarLabelGraphPermutationR6.permutation L phi d n lam z hgraph) g * c.val⁻¹ ∈
        WeightedUnipotentSubgroupsR2.unitSubgroup L (sourceWeights L phi d n lam z hgraph) r hr :=
  CorrectedGraphUnipotentR6.inner_corrected_unipotent _ L _ _
    (sourceWeights_reverse L phi d n lam z hgraph) r hr
    ⟨c.val,fullCentralizer_le L phi d n lam z hgraph c.property⟩ g hg

theorem sourceWeights_ne_pair (a : Lˣ) (ha : weight L phi d n lam a≠0)
    (hne : a⁻¹*(z*a⁻¹)∉stabilizer (weight L phi d n lam)) :
    ∃ i j : Index L phi d n lam,
      sourceWeights L phi d n lam z hgraph i≠sourceWeights L phi d n lam z hgraph j := by
  obtain ⟨i,hi⟩ := ScalarLabelGraphProperR6.supported_index L phi d n lam a ha
  have hn : sourceWeights L phi d n lam z hgraph i≠0 := by
    intro hz
    have hh := (sourceWeights_zero_iff L phi d n lam z hgraph i).mp hz
    rw [hi] at hh
    exact hne hh
  refine ⟨i,ScalarLabelGraphPermutationR6.permutation L phi d n lam z hgraph i,?_⟩
  rw [sourceWeights_reverse]
  omega

theorem coordinates_not_scalar (a : Lˣ) (ha : weight L phi d n lam a≠0)
    (hne : a⁻¹*(z*a⁻¹)∉stabilizer (weight L phi d n lam)) (c : LaurentPolynomial L) :
    (coordinates L phi d n lam z hgraph L).val≠Matrix.scalar (Index L phi d n lam) c := by
  obtain ⟨i,j,hij⟩ := sourceWeights_ne_pair L phi d n lam z hgraph a ha hne
  intro h
  have he (k : Index L phi d n lam) :
      LaurentPolynomial.T (sourceWeights L phi d n lam z hgraph k)=(c : LaurentPolynomial L) := by
    have hk := congrArg (fun A : Matrix (Index L phi d n lam) (Index L phi d n lam)
      (LaurentPolynomial L) => A k k) h
    simpa only [coordinates_matrix,Matrix.scalar_apply,Matrix.diagonal_apply_eq] using hk
  have hd := congrArg LaurentPolynomial.degree ((he i).trans (he j).symm)
  simp only [LaurentPolynomial.degree_T,WithBot.coe_inj] at hd
  exact hij hd

theorem centralizer_ne_top (a : Lˣ) (ha : weight L phi d n lam a≠0)
    (hne : a⁻¹*(z*a⁻¹)∉stabilizer (weight L phi d n lam)) :
    GeneralLinearWeightCentralizerR6.centralizer (Index L phi d n lam)
      (sourceWeights L phi d n lam z hgraph) L≠⊤ := by
  obtain ⟨i,j,hij⟩ := sourceWeights_ne_pair L phi d n lam z hgraph a ha hne
  intro htop
  have hm : permutationUnit L (Equiv.swap i j)∈
      GeneralLinearWeightCentralizerR6.centralizer (Index L phi d n lam)
        (sourceWeights L phi d n lam z hgraph) L := by rw [htop]; trivial
  have hz := (GeneralLinearWeightCentralizerR6.mem_centralizer _ _ _ _).mp hm i j hij
  simp [permutationUnit_apply] at hz

end Feit.ScalarLabelAllGraphCocharacterR6
