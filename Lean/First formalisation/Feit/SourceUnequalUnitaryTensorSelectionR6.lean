import Feit.CenteredUnitaryFormalTensorR6
import Feit.SourceUnequalWeightEquivalenceR6
import Feit.SourceUnequalChosenCoordinatesR6
import Feit.TwoAlphabetPatternFilterR6
import Feit.TwoAlphabetRemainingVectorR6

/-! Exact degree selection and local polynomial transport for the original
unequal GU scalar fibers. The chosen degree is derived from the actual
covector; the remaining degree is derived from the total pattern. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 800000
namespace Feit.SourceUnequalUnitaryTensorSelectionR6
open SourceUnequalWeightEquivalenceR6 SourceUniformAllocationShapesR6
open SourceUnequalChosenCoordinatesR6 CenteredUnipotentCharacterValuesR2
open CenteredUnitaryFormalTensorR6 CenteredUnitaryPolynomialCoordinatesR6
open CenteredScalarProductCoordinatesR6.Unitary CenteredScalarFactorNormalizationR6.Unitary
open CenteredScalarFiberCoordinatesR5 CenteredLinearScalarCentralizerR5
open CenteredUnitaryScalarPairR6 WeightedZeroGradeBlocksR3
open TwoAlphabetNewtonTensorR6 TwoAlphabetTensorVectorsR6
open TwoAlphabetRemainingVectorR6 CenteredThetaPolynomialProductR6
open MultialphabetSelectedTensorR6 SupportedSingleAlphabetR6
open FiniteScalarFrobeniusOrbitsR3

open CenteredUnitaryScalarCentralizerR3
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (L : Type) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L] (ι : K →ₐ[F] L)
  (k a c : ℕ) (hk : 0<k) (hc : 0<c) (hca : c<a)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (x : normOneUnits F K hquad) (hx : x≠1)

local notation "ll" => OrdinaryUnequalLengthsR6.lengths k a c
local notation "ss" => shortest a (hc.trans hca)
local notation "hp" => (positive k a c hk)
local notation "nn" => dimension ll
local notation "ee" => boolEquiv k a c hk hc hca
local notation "ww" => unitaryDegree F L (n:=nn)
local notation "jj" => alphabets F K hquad L ι ll ss hp x ee
local notation "hjj" => alphabets_injective F K hquad L ι ll ss hp x hx ee
local notation "hwj" => alphabet_degree F K hquad L ι ll ss hp x ee
local notation "ii" => shiftedIndex F K hquad L ι ll ss hp hJordan x (1 : productNormal F K hquad ll ss).val
local notation "dd" => fiberDegree ll ss (ee false)

include hx in
theorem pattern_off (o : UnitaryOrbits F L nn) (ho : o ∉ Set.range jj) :
    (ii.1.val o).val=0 := by
  apply inactive_degree F K hquad L ι ll ss hp hJordan x 1 o
  rintro ⟨b,rfl⟩
  apply ho
  refine ⟨(ee).symm b, ?_⟩
  change fiberOrbit F K hquad L ι ll ss hp x (ee ((ee).symm b)) = _
  rw [Equiv.apply_symm_apply]

include L ι hJordan hx in
theorem remaining_total : k+dd=nn := by
  have he := TwoAlphabetPatternFilterR6.target_total ww nn jj hjj hwj ii.1
    (pattern_off F K hquad L ι k a c hk hc hca hJordan x hx)
  change (∑ b : Bool, (ii.1.val (fiberOrbit F K hquad L ι ll ss hp x (ee b))).val) = nn at he
  simp only [fiber_degree F K hquad L ι ll ss hp hJordan x hx 1, Fintype.sum_bool] at he
  have hfiber : fiberDegree ll ss (ee true)=k := actual_degree k a c hk (hc.trans hca) hca (ee true) (by simp)
  rw [hfiber] at he
  exact he

include hx in
theorem pattern_iff (D : ℕ) (P : MvPolynomial (Bool × Fin D) ℂ)
    (hP : @MvPolynomial.IsWeightedHomogeneous ℂ ℕ
      (@CommRing.toCommSemiring ℂ Complex.commRing) (Bool × Fin D) _
      (fun i => i.2.val+1) P
      (CenteredUnitaryPolynomialCoordinatesR6.dimension (OrdinaryUnequalLengthsR6.lengths k a c)))
    (m : Support ℂ D P) :
    monomialPattern ℂ D ww nn jj hjj hwj P hP m = ii.1 ↔ localDegree D m.val true=k := by
  have he := TwoAlphabetPatternFilterR6.pattern_eq_iff ww nn jj hjj hwj ii.1
    (pattern_off F K hquad L ι k a c hk hc hca hJordan x hx) (localDegree D m.val)
    (degree_bound ℂ D nn P hP m) (degree_total ℂ D ww nn jj hwj P hP m)
  change monomialPattern ℂ D ww nn jj hjj hwj P hP m = ii.1 ↔
    localDegree D m.val true = (ii.1.val (fiberOrbit F K hquad L ι ll ss hp x (ee true))).val at he
  have hfiber : fiberDegree ll ss (ee true)=k := actual_degree k a c hk (hc.trans hca) hca (ee true) (by simp)
  rw [fiber_degree F K hquad L ι ll ss hp hJordan x hx 1, hfiber] at he
  exact he

theorem selectedFactors_val (D : ℕ) (P : MvPolynomial (Bool × Fin D) ℂ)
    (hP : @MvPolynomial.IsWeightedHomogeneous ℂ ℕ
      (@CommRing.toCommSemiring ℂ Complex.commRing) (Bool × Fin D) _
      (fun i => i.2.val+1) P
      (CenteredUnitaryPolynomialCoordinatesR6.dimension (OrdinaryUnequalLengthsR6.lengths k a c)))
    (m : Support ℂ D P)
    (hm : monomialPattern ℂ D ww nn jj hjj hwj P hP m = ii.1) (b : Bool) :
    (selectedFactors F K hquad L ι ll ss hp hJordan x hx ee D P hP m hm (ee b)).val =
      localMonomial ℂ nn D (fun _ i => (-1:ℂ)^i.val) m.val b := by
  simp only [selectedFactors, reindexedFactors, castSpace_val]
  exact congrArg (fun z => (localVector ℂ nn D (fun _ i => (-1:ℂ)^i.val) m.val z).val)
    ((ee).symm_apply_apply b)

theorem selected_remaining (D : ℕ) (P : MvPolynomial (Bool × Fin D) ℂ)
    (hP : @MvPolynomial.IsWeightedHomogeneous ℂ ℕ
      (@CommRing.toCommSemiring ℂ Complex.commRing) (Bool × Fin D) _
      (fun i => i.2.val+1) P
      (CenteredUnitaryPolynomialCoordinatesR6.dimension (OrdinaryUnequalLengthsR6.lengths k a c)))
    (m : Support ℂ D P)
    (hm : monomialPattern ℂ D ww nn jj hjj hwj P hP m = ii.1) :
    selectedFactors F K hquad L ι ll ss hp hJordan x hx ee D P hP m hm (ee false) =
      localRemaining ℂ nn D nn k dd P hP
        (remaining_total F K hquad L ι k a c hk hc hca hJordan x hx) m
        ((pattern_iff F K hquad L ι k a c hk hc hca hJordan x hx D P hP m).mp hm) := by
  apply Subtype.ext
  rw [selectedFactors_val, localRemaining_val]
  rfl

end Feit.SourceUnequalUnitaryTensorSelectionR6
