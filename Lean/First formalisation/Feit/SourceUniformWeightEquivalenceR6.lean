import Feit.SourceUniformAllocationShapesR6
import Feit.CenteredScalarFactorNormalizationR6

/-! The actual scalar colors for at least two positive uniform strings are
exactly Bool: true is the chosen shortest string and false its nonempty
complement. The GL/GU fiber orbits are literally the original scalar and
identity alphabets under this equivalence. No polynomial or value input. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace Feit.SourceUniformWeightEquivalenceR6
open CenteredUnipotentCharacterValuesR2 SourceUniformAllocationShapesR6
open CenteredLinearScalarCentralizerR5 WeightedZeroGradeBlocksR3
open CenteredScalarPrimaryFactorsR6 CenteredJordanSumR2
open FiniteScalarFrobeniusOrbitsR3 TorusFourierSupportProjectionR6
open DeterminantScalarTorusR5 CenteredUnitaryScalarCentralizerR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3

variable (k a : ℕ) (hk : 0 < k) (ha : 0 < a) (ha2 : 2 ≤ a)

include hk in
theorem positive (i : Fin a) : 0 < uniformLengths k a i :=
  Nat.mul_pos hk (Nat.sub_pos_of_lt i.isLt)

def chosen : Weight (color (uniformLengths k a) (shortest a ha)) :=
  ⟨1, ⟨⟨shortest a ha, ⟨0, positive k a hk (shortest a ha)⟩⟩, by simp [color]⟩⟩

include ha2 in
theorem zero_ne_shortest : (⟨0,ha⟩ : Fin a) ≠ shortest a ha := by
  intro he
  have hv := congrArg Fin.val he
  change (0 : ℕ) = a-1 at hv
  omega

def remaining : Weight (color (uniformLengths k a) (shortest a ha)) :=
  ⟨0, ⟨⟨⟨0,ha⟩, ⟨0,positive k a hk ⟨0,ha⟩⟩⟩,
    by simp [color,zero_ne_shortest a ha ha2]⟩⟩

def ofBool (b : Bool) : Weight (color (uniformLengths k a) (shortest a ha)) :=
  match b with
  | false => remaining k a hk ha ha2
  | true => chosen k a hk ha

@[simp] theorem ofBool_val (b : Bool) :
    (ofBool k a hk ha ha2 b).val = if b then (1 : ℤ) else 0 := by
  cases b <;> rfl

def boolEquiv : Bool ≃ Weight (color (uniformLengths k a) (shortest a ha)) where
  toFun := ofBool k a hk ha ha2
  invFun b := decide (b.val = 1)
  left_inv b := by cases b <;> simp [ofBool,remaining,chosen]
  right_inv b := by
    apply Subtype.ext
    rcases color_values (uniformLengths k a) (shortest a ha) b with hb | hb
    · simp [ofBool,remaining,chosen,hb]
    · simp [ofBool,remaining,chosen,hb]

def weightEquiv : Weight (color (uniformLengths k a) (shortest a ha)) ≃ Bool :=
  (boolEquiv k a hk ha ha2).symm

@[simp] theorem boolEquiv_val (b : Bool) :
    (boolEquiv k a hk ha ha2 b).val = if b then (1 : ℤ) else 0 :=
  ofBool_val k a hk ha ha2 b

@[simp] theorem weightEquiv_chosen :
    weightEquiv k a hk ha ha2 (chosen k a hk ha) = true := by
  simp [weightEquiv,boolEquiv,chosen]

@[simp] theorem weightEquiv_remaining :
    weightEquiv k a hk ha ha2 (remaining k a hk ha ha2) = false := by
  simp [weightEquiv,boolEquiv,remaining]

namespace Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hn : 1 ≤ Fintype.card (Index (uniformLengths k a)))
  (x : Fˣ)

theorem fiberOrbit_bool (b : Bool) :
    CenteredScalarFactorNormalizationR6.Linear.fiberOrbit F L
      (uniformLengths k a) (shortest a ha) hn x (boolEquiv k a hk ha ha2 b) =
    if b then fixedAlphabet (scalarFrobenius F L) _ hn (linearUnitsEquiv F L x)
      else fixedAlphabet (scalarFrobenius F L) _ hn 1 := by
  cases b <;> simp [CenteredScalarFactorNormalizationR6.Linear.fiberOrbit,
    boolEquiv_val]

end Linear

namespace Unitary
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (L : Type) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L] (e : K →ₐ[F] L)
  (x : normOneUnits F K hquad)

theorem fiberOrbit_bool (b : Bool) :
    CenteredScalarFactorNormalizationR6.Unitary.fiberOrbit F K hquad L e
      (uniformLengths k a) (shortest a ha) (positive k a hk) x
      (boolEquiv k a hk ha ha2 b) =
    if b then fixedAlphabet (inverseFrobenius F L) _
        (CenteredUnitaryTwoAlphabetExpressionR6.dimension_pos
          (uniformLengths k a) (shortest a ha) (positive k a hk))
        (unitaryUnitsEquiv F L K hquad e x)
      else fixedAlphabet (inverseFrobenius F L) _
        (CenteredUnitaryTwoAlphabetExpressionR6.dimension_pos
          (uniformLengths k a) (shortest a ha) (positive k a hk)) 1 := by
  cases b <;> simp [CenteredScalarFactorNormalizationR6.Unitary.fiberOrbit,
    boolEquiv_val]

end Unitary
end Feit.SourceUniformWeightEquivalenceR6
