import Feit.ScalarLabelSemilinearMatchingR7
import Feit.ScalarLabelAffineOrbitActionR6

/-! An actual projectively stabilizing matrix action derives a permutation
preserving the SAME all-pair weight fibers. The affine/graph quotient
commutation is derived from multiplicities, not assumed. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelAllPairMatchingR7
open Matrix StandardUnitaryMatrixActionsR7 WeightCentralizerFixedDeterminantR7
open ScalarLabelSemilinearMatchingR7 ProjectiveDiagonalCentralizerR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelProjectiveCentralizerR6 ScalarLabelWeightedSupportR6
open ScalarLabelAffineOrbitActionR6 ScalarLabelAllGraphWeightsR6
open WeightedScalarStabilizerR6 WeightedAffineGraphActionsR6
variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n) (a : Lˣ)
  (hgraph : ∀x,weight L phi d n lam (a*x⁻¹)=weight L phi d n lam x)
local notation "S" => Index L phi d n lam
local notation "W" => sourceWeights L phi d n lam a hgraph

theorem source_matching (sigma : L≃+*L) (b : Bool)
    (g : GeneralLinearGroup S L) (z : Lˣ)
    (hs : g*matrixAction L sigma b (matrix L phi d n lam)*g⁻¹=
      GeneralLinearGroup.scalar S z*matrix L phi d n lam) :
    ∃ e : Equiv.Perm S,
      (∀i,eigenvalue L phi d n lam (e i)=z⁻¹*scalarAction L b sigma (eigenvalue L phi d n lam i)) ∧
      (∀i j,W (e i)=W (e j) ↔ W i=W j) := by
  obtain ⟨e,he⟩ := exists_matching L S (eigenvalue L phi d n lam) sigma b g z hs
  have hm : ∀x,weight L phi d n lam (z⁻¹*scalarAction L b sigma x)=weight L phi d n lam x := by
    intro x
    have hh := matching_multiplicity L S (eigenvalue L phi d n lam)
      (affine (scalarAction L b sigma) z⁻¹) e he x
    simpa only [multiplicity_eq,affine_apply] using hh
  have hsame (i : S) : W (e i)=W (indexAction L phi d n lam (scalarAction L b sigma) z⁻¹ hm i) := by
    apply (sourceWeights_eq_iff L phi d n lam a hgraph _ _).mpr
    left
    rw [he,indexAction_eigenvalue,affine_apply,inv_mul_cancel]
    exact (stabilizer (weight L phi d n lam)).one_mem
  refine ⟨e,he,fun i j => ?_⟩
  rw [hsame i,hsame j]
  exact weight_fibers L phi d n lam (scalarAction L b sigma) z⁻¹ hm a hgraph i j
end Feit.ScalarLabelAllPairMatchingR7
