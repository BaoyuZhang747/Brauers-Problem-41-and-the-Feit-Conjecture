import Feit.SourceUniformTwoAlphabetTensorR6
import Feit.TwoAlphabetTensorVectorsR6
import Feit.CenteredUnitaryTwoAlphabetExpressionR6
import Feit.OrdinaryUniformSelectorCoordinatesR6
import Feit.CenteredUnitaryFormalTensorR6
import Feit.SourceUniformWeightEquivalenceR6

/-! The original GU two-alphabet vector is the actual finite tensor
numerator with its global unitary sign. All degrees, alphabet distinctness
and homogeneous membership are derived from the original same-psi support.
Literal rank transport gives the raw centered functional's input vector. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceUniformUnitaryNumeratorVectorR6
open MvPolynomial TwoAlphabetNewtonTensorR6 TwoAlphabetTensorVectorsR6
open FiniteDualTwoAlphabetTensorR6 TorusFourierSupportProjectionR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3 FiniteDualSupportAdamsR6
open FiniteUnitaryEigenKernelProfilesR3 FiniteScalarFrobeniusOrbitsR3
open FiniteFrobeniusPowerTransformR3 FiniteDualScalarExpressionsR6
open FiniteDualOrbitPowersR3 OrdinaryUniformSelectorCoordinatesR6
open SourceUniformAllocationShapesR6 CenteredUnipotentCharacterValuesR2
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
open StaircaseYoungDiagramsR2 SourceUniformDualSupportR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0<a) (hstable : Stable (inverseFrobenius F L) k lam)

local notation "n" => rank k a
local notation "label" => unitaryDualLabel F L p ψ k hkp lam a ha hstable
local notation "w" => supportDegree (inverseFrobenius F L) (commonLevel n) n label

def formal (d : ℕ) (c : fixedTorus (inverseFrobenius F L) 1) : MvPolynomial (Bool × Fin d) ℂ :=
  formalProduct ℂ d w
    (fun o => orbitWeight L (inverseFrobenius F L) (-(Nat.card F : ℤ))
      (unitary_apply F L) (unitary_power_conditions F) (commonLevel n) (commonLevel_pos n) n c o.val)
    (fun _ => staircase a)

theorem formal_weighted (d : ℕ) (hd : d = n) (c : fixedTorus (inverseFrobenius F L) 1) :
    (formal F L p ψ k hkp lam a ha hstable d c).IsWeightedHomogeneous (fun i => i.2.val+1) d := by
  have hsum : (∑ o, w o*(staircase a).card)=d := by
    rw [← Finset.sum_mul, unitary_support_degree F L p ψ k hkp lam a ha hstable, hd]
    rfl
  simpa only [formal, hsum] using formalProduct_weighted ℂ d w
    (fun o => orbitWeight L (inverseFrobenius F L) (-(Nat.card F : ℤ))
      (unitary_apply F L) (unitary_power_conditions F) (commonLevel n) (commonLevel_pos n) n c o.val)
    (fun _ => staircase a)

variable (d : ℕ) (hd : d = n) (hdpos : 1 ≤ d)
  (c : fixedTorus (inverseFrobenius F L) 1) (hc : c≠1)

include hc in
theorem alphabets_injective : Function.Injective (alphabets L (inverseFrobenius F L) d hdpos c) := by
  have he : fixedAlphabet (inverseFrobenius F L) d hdpos c ≠
      fixedAlphabet (inverseFrobenius F L) d hdpos 1 := by
    intro he
    apply hc
    apply Subtype.ext
    exact (Quotient.exact (s := Equiv.Perm.SameCycle.setoid (inverseFrobenius F L).toEquiv)
      (congrArg Subtype.val he)).eq_of_right (ScalarOrbitTranslationR6.fixed_one (inverseFrobenius F L) 1)
  intro b₁ b₂ hh
  cases b₁ <;> cases b₂ <;> simp_all [alphabets]

theorem alphabets_degree (b : Bool) :
    unitaryDegree F L (alphabets L (inverseFrobenius F L) d hdpos c b)=1 := by
  cases b <;> exact degree_fixedAlphabet (inverseFrobenius F L) d hdpos _

def sourceVector (F L : Type) [Field F] [Finite F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (p : ℕ) [Fact p.Prime] [CharP L p]
    (ψ : SourceFiniteFieldConventionR5.Convention L p)
    (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
    (a : ℕ) (ha : 0<a) (hstable : Stable (inverseFrobenius F L) k lam)
    (d : ℕ) (hd : d = rank k a) (hdpos : 1 ≤ d)
    (c : fixedTorus (inverseFrobenius F L) 1) (hc : c≠1) :
    MultialphabetSymmetricCoordinatesR3.space ℂ
    (fun o : UnitaryOrbits F L d => unitaryDegree F L o) d d :=
  numeratorVector ℂ d d (fun _ i => (-1 : ℂ)^i.val) (unitaryDegree F L) d
    (alphabets L (inverseFrobenius F L) d hdpos c)
    (alphabets_injective F L d hdpos c hc) (alphabets_degree F L d hdpos c)
    (formal F L p ψ k hkp lam a ha hstable d c) (formal_weighted F L p ψ k hkp lam a ha hstable d hd c)

variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (x : CenteredUnitaryScalarCentralizerR3.normOneUnits F K hquad) (hx : x≠1)

include hx in
theorem scalar_ne : DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e x ≠ 1 := by
  intro he
  exact hx ((DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e).injective
    (he.trans (map_one _).symm))

theorem twoVector_eq_rankVector :
    CenteredUnitaryTwoAlphabetExpressionR6.unitaryTwoVector F K hquad L e n (rank_pos ha) x hx label =
      (-1 : ℂ)^(n/2+k*FiniteGreenAlphabetR3.partitionStatistic (staircase a)) •
        sourceVector F L p ψ k hkp lam a ha hstable n rfl (rank_pos ha)
          (DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e x) (scalar_ne F L K hquad e x hx) := by
  apply Subtype.ext
  rw [CenteredUnitaryTwoAlphabetExpressionR6.unitaryTwoVector_eq_keep]
  rw [MultialphabetSupportProjectionR6.keepVector_val ℂ (unitaryDegree F L) n n
    (fun o => (unitaryDegree_bounds F L o).1)]
  change MultialphabetSupportProjectionR6.keepVariables ℂ n
    (CenteredUnitaryScalarGreenSupportR6.scalarAlphabet F K hquad L e n x)
      (FiniteDualSchurPolynomialsR3.unitaryExpression F L n label) = _
  rw [CenteredUnitaryTwoAlphabetExpressionR6.scalarAlphabet_eq_fixedPair F K hquad L e n (rank_pos ha) x]
  change _ = (-1 : ℂ)^(n/2+k*FiniteGreenAlphabetR3.partitionStatistic (staircase a)) •
    (sourceVector F L p ψ k hkp lam a ha hstable n rfl (rank_pos ha) _ _).val
  rw [sourceVector, numeratorVector_val]
  exact SourceUniformTwoAlphabetTensorR6.unitary_numerator F L p ψ k hkp lam a ha hstable
    _ (scalar_ne F L K hquad e x hx)

theorem twoVector_eq_sourceVector (F L : Type) [Field F] [Finite F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (p : ℕ) [Fact p.Prime] [CharP L p]
    (ψ : SourceFiniteFieldConventionR5.Convention L p)
    (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
    (a : ℕ) (ha : 0<a) (hstable : Stable (inverseFrobenius F L) k lam)
    (d : ℕ) (hd : d = rank k a) (hdpos : 1 ≤ d)
    (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
    (x : CenteredUnitaryScalarCentralizerR3.normOneUnits F K hquad) (hx : x≠1) :
    CenteredUnitaryTwoAlphabetExpressionR6.unitaryTwoVector F K hquad L e d hdpos x hx
      (cast (congrArg (UnitaryLabels F L) hd.symm)
        (unitaryDualLabel F L p ψ k hkp lam a ha hstable)) =
      (-1 : ℂ)^(rank k a/2+k*FiniteGreenAlphabetR3.partitionStatistic (staircase a)) •
        sourceVector F L p ψ k hkp lam a ha hstable d hd hdpos
          (DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e x) (scalar_ne F L K hquad e x hx) := by
  subst d
  exact twoVector_eq_rankVector F L p ψ k hkp lam a ha hstable K hquad e x hx

local notation "D" => ∑ s, uniformLengths k a s
local notation "hp" => SourceUniformWeightEquivalenceR6.positive k a (NeZero.pos k)
local notation "hDp" => CenteredUnitaryTwoAlphabetExpressionR6.dimension_pos
  (uniformLengths k a) (shortest a ha) hp
local notation "cc" => DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e x

variable (ha2 : 2 ≤ a)

theorem actual_alphabets :
    CenteredUnitaryFormalTensorR6.alphabets F K hquad L e (uniformLengths k a) (shortest a ha) hp x
      (SourceUniformWeightEquivalenceR6.boolEquiv k a (NeZero.pos k) ha ha2) =
      alphabets L (inverseFrobenius F L) D hDp cc := by
  funext b
  exact SourceUniformWeightEquivalenceR6.Unitary.fiberOrbit_bool k a (NeZero.pos k) ha ha2
    F K hquad L e x b

theorem original_twoVector_eq_numeratorVector :
    CenteredUnitaryTwoAlphabetExpressionR6.unitaryTwoVector F K hquad L e D hDp x hx
      (cast (congrArg (UnitaryLabels F L) (Eq.symm (sum_lengths_rank k a))) label) =
      (-1 : ℂ)^(n/2+k*FiniteGreenAlphabetR3.partitionStatistic (staircase a)) •
      numeratorVector ℂ D D (fun _ i => (-1 : ℂ)^i.val) (unitaryDegree F L) D
        (CenteredUnitaryFormalTensorR6.alphabets F K hquad L e (uniformLengths k a) (shortest a ha) hp x
          (SourceUniformWeightEquivalenceR6.boolEquiv k a (NeZero.pos k) ha ha2))
        (CenteredUnitaryFormalTensorR6.alphabets_injective F K hquad L e (uniformLengths k a) (shortest a ha) hp x hx
          (SourceUniformWeightEquivalenceR6.boolEquiv k a (NeZero.pos k) ha ha2))
        (CenteredUnitaryFormalTensorR6.alphabet_degree F K hquad L e (uniformLengths k a) (shortest a ha) hp x
          (SourceUniformWeightEquivalenceR6.boolEquiv k a (NeZero.pos k) ha ha2))
        (formal F L p ψ k hkp lam a ha hstable D cc)
        (formal_weighted F L p ψ k hkp lam a ha hstable D (sum_lengths_rank k a) cc) := by
  rw [twoVector_eq_sourceVector F L p ψ k hkp lam a ha hstable D (sum_lengths_rank k a) hDp K hquad e x hx]
  apply congrArg (fun z => (-1 : ℂ)^(n/2+k*FiniteGreenAlphabetR3.partitionStatistic (staircase a)) • z)
  apply Subtype.ext
  rw [sourceVector, numeratorVector_val, numeratorVector_val, actual_alphabets F L k a ha K hquad e x ha2]

end Feit.SourceUniformUnitaryNumeratorVectorR6
