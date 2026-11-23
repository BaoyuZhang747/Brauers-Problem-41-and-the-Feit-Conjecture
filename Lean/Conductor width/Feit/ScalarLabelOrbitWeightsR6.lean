import Feit.FiniteQuotientBalancedWeightsR6
import Feit.ScalarLabelGraphOrbitQuotientR6
import Feit.ScalarLabelGraphProperR6

/-! Balanced weights separate EVERY orbit of the full weighted scalar
stabilizer of the original source label. Their literal matrix centralizer
contains the full projective centralizer and is proper for two distinct
supported orbits. No graph permutation or chosen geometric Levi is assumed. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelOrbitWeightsR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelGraphOrbitQuotientR6 WeightedScalarStabilizerR6
open ProjectiveDiagonalCentralizerR6 FullProjectiveCentralizerR6
open MatrixPermutationConjugationR3

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n)
local instance orbitFintype : Fintype (Orbit L phi d n lam) := Fintype.ofFinite _

def sourceWeights : Index L phi d n lam → ℤ :=
  FiniteQuotientBalancedWeightsR6.weights (Index L phi d n lam)
    (Orbit L phi d n lam) (orbitClass L phi d n lam)

theorem sourceWeights_sum : ∑i, sourceWeights L phi d n lam i = 0 :=
  FiniteQuotientBalancedWeightsR6.weights_sum _ _ _

theorem sourceWeights_eq_iff (i j : Index L phi d n lam) :
    sourceWeights L phi d n lam i = sourceWeights L phi d n lam j ↔
      (eigenvalue L phi d n lam i)⁻¹ * eigenvalue L phi d n lam j ∈
        stabilizer (weight L phi d n lam) := by
  unfold sourceWeights
  rw [FiniteQuotientBalancedWeightsR6.weights_eq_iff, orbitClass_eq_iff]

theorem fullCentralizer_le :
    fullCentralizer L (Index L phi d n lam) (matrix L phi d n lam) ≤
      GeneralLinearWeightCentralizerR6.centralizer (Index L phi d n lam)
        (sourceWeights L phi d n lam) L := by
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
  apply (FiniteQuotientBalancedWeightsR6.weights_eq_iff _ _ _ i j).mpr
  exact orbitClass_eq_of_scalar L phi d n lam c hH i j he

theorem fibers_equivariant (pi : Equiv.Perm (Index L phi d n lam))
    (tau : Equiv.Perm (Orbit L phi d n lam))
    (hq : ∀i, orbitClass L phi d n lam (pi i) = tau (orbitClass L phi d n lam i))
    (i j : Index L phi d n lam) :
    sourceWeights L phi d n lam (pi i) = sourceWeights L phi d n lam (pi j) ↔
      sourceWeights L phi d n lam i = sourceWeights L phi d n lam j :=
  FiniteQuotientBalancedWeightsR6.fibers_equivariant _ _ _ pi tau hq i j

theorem sourceWeights_ne_pair (x y : Lˣ)
    (hx : weight L phi d n lam x ≠ 0) (hy : weight L phi d n lam y ≠ 0)
    (hxy : x⁻¹*y ∉ stabilizer (weight L phi d n lam)) :
    ∃ i j : Index L phi d n lam, sourceWeights L phi d n lam i ≠ sourceWeights L phi d n lam j := by
  obtain ⟨i,hi⟩ := ScalarLabelGraphProperR6.supported_index L phi d n lam x hx
  obtain ⟨j,hj⟩ := ScalarLabelGraphProperR6.supported_index L phi d n lam y hy
  refine ⟨i,j,?_⟩
  intro he
  have hh := (sourceWeights_eq_iff L phi d n lam i j).mp he
  rw [hi,hj] at hh
  exact hxy hh

theorem centralizer_ne_top (x y : Lˣ)
    (hx : weight L phi d n lam x ≠ 0) (hy : weight L phi d n lam y ≠ 0)
    (hxy : x⁻¹*y ∉ stabilizer (weight L phi d n lam)) :
    GeneralLinearWeightCentralizerR6.centralizer (Index L phi d n lam)
      (sourceWeights L phi d n lam) L ≠ ⊤ := by
  obtain ⟨i,j,hij⟩ := sourceWeights_ne_pair L phi d n lam x y hx hy hxy
  intro htop
  have hm : permutationUnit L (Equiv.swap i j) ∈
      GeneralLinearWeightCentralizerR6.centralizer (Index L phi d n lam)
        (sourceWeights L phi d n lam) L := by rw [htop]; trivial
  have hz := (GeneralLinearWeightCentralizerR6.mem_centralizer _ _ _ _).mp hm i j hij
  simp [permutationUnit_apply] at hz

end Feit.ScalarLabelOrbitWeightsR6
