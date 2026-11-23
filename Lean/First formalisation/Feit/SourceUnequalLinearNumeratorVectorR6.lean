import Feit.SourceUnequalTwoAlphabetTensorR6
import Feit.CenteredLinearFormalTensorR6
import Feit.FullGreenLinearReindexR6
import Feit.SourceUnequalLinearThetaFunctionalR6
import Feit.SourceUnequalWeightEquivalenceR6

/-! The original unequal GL two-alphabet Green vector is the constructed tensor
numerator of the original same-psi unequal support. The formal variables
may be indexed by the equal raw matrix dimension, while the source support
and its orbit weights remain unchanged. Actual fiber alphabets are then
identified through the proved Bool equivalence. No vector identity is an
input to the final original-source comparison. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceUnequalLinearNumeratorVectorR6
open MvPolynomial TwoAlphabetNewtonTensorR6 TwoAlphabetTensorVectorsR6
open FiniteDualTwoAlphabetTensorR6 TorusFourierSupportProjectionR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3 FiniteDualSupportAdamsR6
open FiniteMatrixPrimaryOrbitsR3 FiniteScalarFrobeniusOrbitsR3
open FiniteFrobeniusPowerTransformR3 FiniteDualScalarExpressionsR6 FiniteDualOrbitPowersR3
open OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6 SourceUnequalActualAdamsR6
open StaircaseYoungDiagramsR2 SourceUnequalDualSupportR6
open OrdinaryUnequalSelectorCoordinatesR6 CenteredUnipotentCharacterValuesR2
open SourceUniformAllocationShapesR6 CenteredJordanSumR2

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hbpos : 0 < b) (hstable : Stable (scalarFrobenius F L) k lam)

local notation "n" => rank k a b
local notation "label" => linearLabel F L p ψ k h2kp lam a b ha hbpos hstable
local notation "w" => supportDegree (scalarFrobenius F L) (commonLevel n) n label

def formal (d : ℕ) (c : fixedTorus (scalarFrobenius F L) 1) :
    MvPolynomial (Bool × Fin d) ℂ :=
  formalProduct ℂ d w
    (fun o => orbitWeight L (scalarFrobenius F L) (Nat.card F : ℤ)
      (fun y => by simpa only [zpow_natCast] using linear_apply F L y)
      (linear_power_conditions F) (commonLevel n) (commonLevel_pos n) n c o.val)
    (fun o => (label).val o.val)

theorem formal_weighted (d : ℕ) (hd : d = n)
    (c : fixedTorus (scalarFrobenius F L) 1) :
    (formal F L p ψ k h2kp lam a b ha hbpos hstable d c).IsWeightedHomogeneous
      (fun i => i.2.val+1) d := by
  have hsum : (∑ o, w o*((label).val o.val).card) = d :=
    (SourceUnequalLinearThetaFunctionalR6.support_weighted_card F L p ψ k h2kp lam a b ha hbpos hstable).trans hd.symm
  simpa only [formal, hsum] using formalProduct_weighted ℂ d w
    (fun o => orbitWeight L (scalarFrobenius F L) (Nat.card F : ℤ)
      (fun y => by simpa only [zpow_natCast] using linear_apply F L y)
      (linear_power_conditions F) (commonLevel n) (commonLevel_pos n) n c o.val)
    (fun o => (label).val o.val)

variable (d : ℕ) (hd : d = n) (hdpos : 1 ≤ d)
  (c : fixedTorus (scalarFrobenius F L) 1) (hc : c ≠ 1)

include hc in
theorem alphabets_injective :
    Function.Injective (alphabets L (scalarFrobenius F L) d hdpos c) := by
  have he : fixedAlphabet (scalarFrobenius F L) d hdpos c ≠
      fixedAlphabet (scalarFrobenius F L) d hdpos 1 := by
    intro he
    apply hc
    apply Subtype.ext
    exact (Quotient.exact (s := Equiv.Perm.SameCycle.setoid (scalarFrobenius F L).toEquiv)
      (congrArg Subtype.val he)).eq_of_right (ScalarOrbitTranslationR6.fixed_one (scalarFrobenius F L) 1)
  intro b₁ b₂ hh
  cases b₁ <;> cases b₂ <;> simp_all [alphabets]

theorem alphabets_degree (b : Bool) :
    linearDegree F L (alphabets L (scalarFrobenius F L) d hdpos c b) = 1 := by
  cases b <;> exact degree_fixedAlphabet (scalarFrobenius F L) d hdpos _

def sourceVector (d : ℕ) (hd : d = rank k a b) (hdpos : 1 ≤ d)
    (c : fixedTorus (scalarFrobenius F L) 1) (hc : c ≠ 1) :
    MultialphabetSymmetricCoordinatesR3.space ℂ
    (linearDegree F L : LinearOrbits F L d → ℕ) d d :=
  numeratorVector ℂ d d (fun _ i => (-1 : ℂ)^i.val) (linearDegree F L) d
    (alphabets L (scalarFrobenius F L) d hdpos c)
    (alphabets_injective F L d hdpos c hc) (alphabets_degree F L d hdpos c)
    (formal F L p ψ k h2kp lam a b ha hbpos hstable d c)
    (formal_weighted F L p ψ k h2kp lam a b ha hbpos hstable d hd c)

variable (x : Fˣ) (hx : x ≠ 1)

include hx in
theorem scalar_ne : DeterminantScalarTorusR5.linearUnitsEquiv F L x ≠ 1 := by
  intro he
  exact hx ((DeterminantScalarTorusR5.linearUnitsEquiv F L).injective
    (he.trans (map_one _).symm))

theorem twoVector_eq_rankVector :
    CenteredScalarTwoAlphabetExpressionR6.linearTwoVector F L n (rank_pos ha hbpos) x hx label =
      sourceVector F L p ψ k h2kp lam a b ha hbpos hstable n rfl (rank_pos ha hbpos)
        (DeterminantScalarTorusR5.linearUnitsEquiv F L x) (scalar_ne F L x hx) := by
  apply Subtype.ext
  rw [CenteredScalarTwoAlphabetExpressionR6.linearTwoVector_eq_keep]
  rw [MultialphabetSupportProjectionR6.keepVector_val ℂ (linearDegree F L) n n
    (fun o => (linearDegree_bounds F L o).1)]
  change MultialphabetSupportProjectionR6.keepVariables ℂ n
    (CenteredScalarGreenSupportR6.scalarAlphabet F L n x)
      (FiniteDualSchurPolynomialsR3.linearExpression F L n label) = _
  rw [CenteredScalarTwoAlphabetExpressionR6.scalarAlphabet_eq_fixedPair F L n (rank_pos ha hbpos) x]
  rw [sourceVector, numeratorVector_val]
  exact SourceUnequalTwoAlphabetTensorR6.linear_numerator F L p ψ k h2kp lam a b ha hbpos hstable
    _ (scalar_ne F L x hx)

theorem twoVector_eq_sourceVector
    (F L : Type) [Field F] [Finite F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (p : ℕ) [Fact p.Prime] [CharP L p]
    (ψ : SourceFiniteFieldConventionR5.Convention L p)
    (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p) (lam : Lˣ)
    (a b : ℕ) (ha : 0 < a) (hbpos : 0 < b) (hstable : Stable (scalarFrobenius F L) k lam)
    (d : ℕ) (hd : d = rank k a b) (hdpos : 1 ≤ d)
    (x : Fˣ) (hx : x ≠ 1) :
    CenteredScalarTwoAlphabetExpressionR6.linearTwoVector F L d hdpos x hx
      (cast (congrArg (LinearLabels F L) hd.symm)
        (linearLabel F L p ψ k h2kp lam a b ha hbpos hstable)) =
      sourceVector F L p ψ k h2kp lam a b ha hbpos hstable d hd hdpos
        (DeterminantScalarTorusR5.linearUnitsEquiv F L x) (scalar_ne F L x hx) := by
  subst d
  exact twoVector_eq_rankVector F L p ψ k h2kp lam a b ha hbpos hstable x hx

variable (hab : b<a)

local notation "D" => Fintype.card (Index (OrdinaryUnequalLengthsR6.lengths k a b))
local notation "hD" => FullGreenLinearReindexR6.centered_card (OrdinaryUnequalLengthsR6.lengths k a b) n (OrdinaryUnequalLengthsR6.sum_lengths_rank k a b hab.le)
include ha hbpos hab in
theorem dimension_pos : 0 < D := by
  rw [hD]
  exact rank_pos ha hbpos

local notation "hDp" => dimension_pos k a b ha hbpos hab
local notation "cc" => DeterminantScalarTorusR5.linearUnitsEquiv F L x



theorem actual_alphabets :
    CenteredLinearFormalTensorR6.alphabets F L (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha) hDp x
      (SourceUnequalWeightEquivalenceR6.boolEquiv k a b (NeZero.pos k) hbpos hab) =
      alphabets L (scalarFrobenius F L) D hDp cc := by
  funext t
  exact SourceUnequalWeightEquivalenceR6.Linear.fiberOrbit_bool k a b (NeZero.pos k) hbpos hab
    F L hDp x t

theorem original_twoVector_eq_numeratorVector :
    CenteredScalarTwoAlphabetExpressionR6.linearTwoVector F L D hDp x hx
      (cast (congrArg (LinearLabels F L) (Eq.symm hD)) label) =
      numeratorVector ℂ D D (fun _ i => (-1 : ℂ)^i.val) (linearDegree F L) D
        (CenteredLinearFormalTensorR6.alphabets F L (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha) hDp x
          (SourceUnequalWeightEquivalenceR6.boolEquiv k a b (NeZero.pos k) hbpos hab))
        (CenteredLinearFormalTensorR6.alphabets_injective F L (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha) hDp x hx
          (SourceUnequalWeightEquivalenceR6.boolEquiv k a b (NeZero.pos k) hbpos hab))
        (CenteredLinearFormalTensorR6.alphabet_degree F L (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha) hDp x
          (SourceUnequalWeightEquivalenceR6.boolEquiv k a b (NeZero.pos k) hbpos hab))
        (formal F L p ψ k h2kp lam a b ha hbpos hstable D cc)
        (formal_weighted F L p ψ k h2kp lam a b ha hbpos hstable D hD cc) := by
  rw [twoVector_eq_sourceVector F L p ψ k h2kp lam a b ha hbpos hstable D hD hDp x hx]
  apply Subtype.ext
  rw [sourceVector, numeratorVector_val, numeratorVector_val, actual_alphabets F L k a b ha hbpos x hab]

end Feit.SourceUnequalLinearNumeratorVectorR6
