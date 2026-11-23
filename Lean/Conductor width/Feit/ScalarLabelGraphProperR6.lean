import Feit.ScalarLabelGraphCocharacterR6

/-! A supported exchanged scalar orbit gives a non-scalar Laurent
cocharacter on the actual original index and a proper actual matrix
centralizer. These are point and coordinate statements, not a Levi or
rational-descent assertion. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelGraphProperR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open ScalarLabelProjectiveCentralizerR6 ScalarLabelGraphCocharacterR6
open WeightedScalarStabilizerR6 MatrixPermutationConjugationR3

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n) (z a : Lˣ)

theorem supported_index (ha : weight L phi d n lam a≠0) :
    ∃ i : Index L phi d n lam,eigenvalue L phi d n lam i=a := by
  have ht : a∈fixedTorus phi d := by
    by_contra ht
    apply ha
    unfold weight
    rw [pointLabel_outside L phi d n lam a ht]
    rfl
  exact ⟨⟨⟨a,ht⟩,⟨0,Nat.pos_iff_ne_zero.mpr ha⟩⟩,rfl⟩

variable (hgraph : ∀x : Lˣ,weight L phi d n lam (z*x⁻¹)=weight L phi d n lam x)
include hgraph

theorem actual_pair (ha : weight L phi d n lam a≠0)
    (hne : a⁻¹*(z*a⁻¹)∉stabilizer (weight L phi d n lam)) :
    ∃ i j : Index L phi d n lam,
      sourceWeights L phi d n lam z a i=1 ∧ sourceWeights L phi d n lam z a j= -1 := by
  obtain ⟨i,hi⟩ := supported_index L phi d n lam a ha
  exact ⟨i,ScalarLabelGraphPermutationR6.permutation L phi d n lam z hgraph i,
    weights_at_actual_pair L phi d n lam z a hgraph i hi hne⟩

theorem coordinates_not_scalar (ha : weight L phi d n lam a≠0)
    (hne : a⁻¹*(z*a⁻¹)∉stabilizer (weight L phi d n lam)) (c : LaurentPolynomial L) :
    (coordinates L phi d n lam z a hgraph L).val≠Matrix.scalar (Index L phi d n lam) c := by
  obtain ⟨i,j,hi,hj⟩ := actual_pair L phi d n lam z a hgraph ha hne
  intro h
  have he (k : Index L phi d n lam) :
      LaurentPolynomial.T (sourceWeights L phi d n lam z a k)=(c : LaurentPolynomial L) := by
    have hk := congrArg (fun A : Matrix (Index L phi d n lam) (Index L phi d n lam)
      (LaurentPolynomial L) => A k k) h
    simpa only [coordinates_matrix,Matrix.scalar_apply,Matrix.diagonal_apply_eq] using hk
  have hd := congrArg LaurentPolynomial.degree ((he i).trans (he j).symm)
  simp only [LaurentPolynomial.degree_T,WithBot.coe_inj,hi,hj] at hd
  norm_num at hd

theorem centralizer_ne_top (ha : weight L phi d n lam a≠0)
    (hne : a⁻¹*(z*a⁻¹)∉stabilizer (weight L phi d n lam)) :
    GeneralLinearWeightCentralizerR6.centralizer (Index L phi d n lam)
      (sourceWeights L phi d n lam z a) L≠⊤ := by
  obtain ⟨i,j,hi,hj⟩ := actual_pair L phi d n lam z a hgraph ha hne
  have hw : sourceWeights L phi d n lam z a i≠sourceWeights L phi d n lam z a j := by
    rw [hi,hj]
    norm_num
  intro htop
  have hm : permutationUnit L (Equiv.swap i j)∈
      GeneralLinearWeightCentralizerR6.centralizer (Index L phi d n lam)
        (sourceWeights L phi d n lam z a) L := by rw [htop]; trivial
  have hz := (GeneralLinearWeightCentralizerR6.mem_centralizer _ _ _ _).mp hm i j hw
  simp [permutationUnit_apply] at hz

end Feit.ScalarLabelGraphProperR6
