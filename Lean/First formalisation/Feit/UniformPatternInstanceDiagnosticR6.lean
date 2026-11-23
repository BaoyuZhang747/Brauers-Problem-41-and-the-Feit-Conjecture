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
set_option maxHeartbeats 100000
namespace Feit.UniformPatternInstanceDiagnosticR6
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


variable (D N : ℕ) (P : MvPolynomial (Bool × Fin D) ℂ)
variable (hN : P.IsWeightedHomogeneous (fun i => i.2.val+1) N)
variable (hDim : P.IsWeightedHomogeneous (fun i => i.2.val+1)
  (CenteredLinearPolynomialCoordinatesR6.dimension (uniformLengths k a)))
#check (show @MvPolynomial.IsWeightedHomogeneous ℂ ℕ
  (@CommRing.toCommSemiring ℂ Complex.commRing) (Bool × Fin D)
  Nat.instAddCommMonoid (fun i => i.2.val+1) P N from hN)
#check (show @MvPolynomial.IsWeightedHomogeneous ℂ ℕ
  (@CommRing.toCommSemiring ℂ Complex.commRing) (Bool × Fin D)
  Nat.instAddCommMonoid (fun i => i.2.val+1) P
  (CenteredLinearPolynomialCoordinatesR6.dimension (uniformLengths k a)) from hDim)
variable (hExact : @MvPolynomial.IsWeightedHomogeneous ℂ ℕ
  (@CommRing.toCommSemiring ℂ Complex.commRing) (Bool × Fin D)
  Nat.instAddCommMonoid (fun i => i.2.val+1) P
  (CenteredLinearPolynomialCoordinatesR6.dimension (uniformLengths k a)))
#check fun (m : Support ℂ D P) => monomialPattern ℂ D ww nn jj hjj hwj P hExact m
#check fun (m : Support ℂ D P) => monomialPattern ℂ D ww nn jj hjj hwj P hDim m
end Feit.UniformPatternInstanceDiagnosticR6
