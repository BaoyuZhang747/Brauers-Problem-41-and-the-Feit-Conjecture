import Feit.CenteredLinearFormalTensorR6
import Feit.SourceUniformWeightEquivalenceR6
import Feit.SourceUniformChosenCoordinatesR6
import Feit.TwoAlphabetPatternFilterR6
import Feit.TwoAlphabetRemainingVectorR6

/-! Exact degree selection and local polynomial transport for the original
uniform GL scalar fibers. The chosen degree is derived from the actual
covector; the remaining degree is derived from the total pattern. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 800000
namespace Feit.SourceUniformLinearTensorSelectionR6
open SourceUniformWeightEquivalenceR6 SourceUniformAllocationShapesR6
open SourceUniformChosenCoordinatesR6 CenteredUnipotentCharacterValuesR2
open CenteredLinearFormalTensorR6 CenteredLinearPolynomialCoordinatesR6
open CenteredScalarProductCoordinatesR6.Linear CenteredScalarFactorNormalizationR6.Linear
open CenteredScalarFiberCoordinatesR5 CenteredLinearScalarCentralizerR5
open CenteredScalarCentralizerPairR6 WeightedZeroGradeBlocksR3
open TwoAlphabetNewtonTensorR6 TwoAlphabetTensorVectorsR6
open TwoAlphabetRemainingVectorR6 CenteredThetaPolynomialProductR6
open MultialphabetSelectedTensorR6 SupportedSingleAlphabetR6
open FiniteScalarFrobeniusOrbitsR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (k a : ℕ) (hk : 0<k) (ha : 0<a) (ha2 : 2≤a)
  (hn : 1≤dimension (uniformLengths k a))
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (x : Fˣ) (hx : x≠1)

local notation "ll" => uniformLengths k a
local notation "ss" => shortest a ha
local notation "nn" => dimension ll
local notation "ee" => boolEquiv k a hk ha ha2
local notation "ww" => linearDegree F L (n:=nn)
local notation "jj" => alphabets F L ll ss hn x ee
local notation "hjj" => alphabets_injective F L ll ss hn x hx ee
local notation "hwj" => alphabet_degree F L ll ss hn x ee
local notation "ii" => shiftedIndex F L ll ss hJordan x (1 : productNormal F ll ss).val
local notation "dd" => fiberDegree ll ss (ee false)

include hx in
theorem pattern_off (o : LinearOrbits F L nn) (ho : o ∉ Set.range jj) :
    (ii.1.val o).val=0 := by
  apply inactive_degree F L ll ss hn hJordan x 1 o
  rintro ⟨b,rfl⟩
  apply ho
  refine ⟨(ee).symm b, ?_⟩
  change fiberOrbit F L ll ss hn x (ee ((ee).symm b)) = _
  rw [Equiv.apply_symm_apply]

include L hn hJordan hx in
theorem remaining_total : k+dd=nn := by
  have he := TwoAlphabetPatternFilterR6.target_total ww nn jj hjj hwj ii.1
    (pattern_off F L k a hk ha ha2 hn hJordan x hx)
  change (∑ b : Bool, (ii.1.val (fiberOrbit F L ll ss hn x (ee b))).val) = nn at he
  simp only [fiber_degree F L ll ss hn hJordan x hx 1, Fintype.sum_bool] at he
  have hc : fiberDegree ll ss (ee true)=k := actual_degree k a hk ha (ee true) (by simp)
  rw [hc] at he
  exact he

include hx in
theorem pattern_iff (D : ℕ) (P : MvPolynomial (Bool × Fin D) ℂ)
    (hP : @MvPolynomial.IsWeightedHomogeneous ℂ ℕ
      (@CommRing.toCommSemiring ℂ Complex.commRing) (Bool × Fin D) _
      (fun i => i.2.val+1) P
      (CenteredLinearPolynomialCoordinatesR6.dimension (uniformLengths k a)))
    (m : Support ℂ D P) :
    monomialPattern ℂ D ww nn jj hjj hwj P hP m = ii.1 ↔ localDegree D m.val true=k := by
  have he := TwoAlphabetPatternFilterR6.pattern_eq_iff ww nn jj hjj hwj ii.1
    (pattern_off F L k a hk ha ha2 hn hJordan x hx) (localDegree D m.val)
    (degree_bound ℂ D nn P hP m) (degree_total ℂ D ww nn jj hwj P hP m)
  change monomialPattern ℂ D ww nn jj hjj hwj P hP m = ii.1 ↔
    localDegree D m.val true = (ii.1.val (fiberOrbit F L ll ss hn x (ee true))).val at he
  have hc : fiberDegree ll ss (ee true)=k := actual_degree k a hk ha (ee true) (by simp)
  rw [fiber_degree F L ll ss hn hJordan x hx 1, hc] at he
  exact he

theorem selectedFactors_val (D : ℕ) (P : MvPolynomial (Bool × Fin D) ℂ)
    (hP : @MvPolynomial.IsWeightedHomogeneous ℂ ℕ
      (@CommRing.toCommSemiring ℂ Complex.commRing) (Bool × Fin D) _
      (fun i => i.2.val+1) P
      (CenteredLinearPolynomialCoordinatesR6.dimension (uniformLengths k a)))
    (m : Support ℂ D P)
    (hm : monomialPattern ℂ D ww nn jj hjj hwj P hP m = ii.1) (b : Bool) :
    (selectedFactors F L ll ss hn hJordan x hx ee D P hP m hm (ee b)).val =
      localMonomial ℂ nn D (fun _ i => (-1:ℂ)^i.val) m.val b := by
  simp only [selectedFactors, reindexedFactors, castSpace_val]
  exact congrArg (fun z => (localVector ℂ nn D (fun _ i => (-1:ℂ)^i.val) m.val z).val)
    ((ee).symm_apply_apply b)

theorem selected_remaining (D : ℕ) (P : MvPolynomial (Bool × Fin D) ℂ)
    (hP : @MvPolynomial.IsWeightedHomogeneous ℂ ℕ
      (@CommRing.toCommSemiring ℂ Complex.commRing) (Bool × Fin D) _
      (fun i => i.2.val+1) P
      (CenteredLinearPolynomialCoordinatesR6.dimension (uniformLengths k a)))
    (m : Support ℂ D P)
    (hm : monomialPattern ℂ D ww nn jj hjj hwj P hP m = ii.1) :
    selectedFactors F L ll ss hn hJordan x hx ee D P hP m hm (ee false) =
      localRemaining ℂ nn D nn k dd P hP
        (remaining_total F L k a hk ha ha2 hn hJordan x hx) m
        ((pattern_iff F L k a hk ha ha2 hn hJordan x hx D P hP m).mp hm) := by
  apply Subtype.ext
  rw [selectedFactors_val, localRemaining_val]
  rfl

end Feit.SourceUniformLinearTensorSelectionR6
