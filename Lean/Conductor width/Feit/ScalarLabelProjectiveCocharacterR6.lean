import Feit.ScalarLabelProjectiveCentralizerR6
import Feit.ProjectiveCentralizerCocharacterR6

/-! A concrete determinant-one cocharacter and proper block subgroup from
two original full-weighted-scalar orbits. The matrix is the actual diagonal
realization of the original finite-torus label. Rational descent and
algebraic connectedness/quasi-isolation are not asserted. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelProjectiveCocharacterR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open FullProjectiveCentralizerR6 WeightedScalarStabilizerR6 WeightedZeroGradeUnitsR3

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n)

def indexAt (x : Lˣ) (hx : weight L phi d n lam x≠0) : Index L phi d n lam :=
  ⟨⟨x,by
    by_contra ht
    apply hx
    unfold weight
    rw [pointLabel_outside L phi d n lam x ht]
    rfl⟩,⟨0,Nat.pos_iff_ne_zero.mpr hx⟩⟩

theorem eigenvalue_indexAt (x : Lˣ) (hx : weight L phi d n lam x≠0) :
    eigenvalue L phi d n lam (indexAt L phi d n lam x hx)=x := rfl

def sourceWeights (x : Lˣ) : Index L phi d n lam→ℤ :=
  ProjectiveCentralizerCocharacterR6.weights L (Index L phi d n lam)
    (eigenvalue L phi d n lam) x

theorem source_weights_sum (x : Lˣ) : ∑i,sourceWeights L phi d n lam x i=0 :=
  ProjectiveCentralizerCocharacterR6.weights_sum L _ (eigenvalue L phi d n lam) x

theorem source_laurent_det_one (x : Lˣ) :
    (IntegerWeightCocharacterLaurentR3.coordinates L (sourceWeights L phi d n lam x)).val.det=1 :=
  ProjectiveCentralizerCocharacterR6.determinant_coordinates L _ (eigenvalue L phi d n lam) x

theorem source_cocharacter_det_one (x t : Lˣ) :
    (IntegerWeightCocharacterR3.cocharacter L (sourceWeights L phi d n lam x) t).val.det=1 :=
  ProjectiveCentralizerCocharacterR6.determinant_cocharacter L _ (eigenvalue L phi d n lam) x t

theorem source_fullCentralizer_le (x : Lˣ) :
    fullCentralizer L (Index L phi d n lam) (matrix L phi d n lam) ≤
      degreeZeroUnits (sourceWeights L phi d n lam x) L :=
  ProjectiveCentralizerCocharacterR6.fullCentralizer_le_degreeZero L _ (eigenvalue L phi d n lam) x

theorem source_commutes_cocharacter (x t : Lˣ)
    (g : fullCentralizer L (Index L phi d n lam) (matrix L phi d n lam)) :
    g.val*IntegerWeightCocharacterR3.cocharacter L (sourceWeights L phi d n lam x) t=
      IntegerWeightCocharacterR3.cocharacter L (sourceWeights L phi d n lam x) t*g.val :=
  ProjectiveCentralizerCocharacterR6.commutes_cocharacter L _ (eigenvalue L phi d n lam) x g t

theorem source_two_orbits_proper (x y : Lˣ)
    (hx : weight L phi d n lam x≠0) (hy : weight L phi d n lam y≠0)
    (hxy : x⁻¹*y∉stabilizer (weight L phi d n lam)) :
    degreeZeroUnits (sourceWeights L phi d n lam x) L≠⊤ := by
  have hH := congrArg stabilizer (multiplicity_fun_eq L phi d n lam)
  apply ProjectiveCentralizerCocharacterR6.degreeZero_proper L (Index L phi d n lam)
    (eigenvalue L phi d n lam) x (indexAt L phi d n lam x hx) (indexAt L phi d n lam y hy)
  · simp only [eigenvalue_indexAt,inv_mul_cancel,Subgroup.one_mem]
  · rw [eigenvalue_indexAt]
    intro hz
    exact hxy (Eq.mp (congrArg (fun H : Subgroup Lˣ => x⁻¹*y∈H) hH) hz)

end Feit.ScalarLabelProjectiveCocharacterR6
