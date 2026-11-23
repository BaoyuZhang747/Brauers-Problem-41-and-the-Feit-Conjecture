import Feit.SourceUniformWeightEquivalenceR6
import Feit.OrdinaryUnequalLengthsR6

/-! The actual unequal shortest-string scalar colors are exactly Bool.
True is the original last string; false is its nonempty complement. The
GL/GU factor orbits are the original chosen scalar and identity alphabets.
Lengths remain the full row sums k*(delta_a+delta_b), with 0<b<a.
Source: unequal_staircases.tex 251--258. No value or polynomial premise. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace Feit.SourceUnequalWeightEquivalenceR6
open SourceUniformAllocationShapesR6
open CenteredLinearScalarCentralizerR5 WeightedZeroGradeBlocksR3
open CenteredScalarPrimaryFactorsR6 CenteredJordanSumR2
open FiniteScalarFrobeniusOrbitsR3 TorusFourierSupportProjectionR6
open DeterminantScalarTorusR5 CenteredUnitaryScalarCentralizerR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3

variable (k a b : ℕ) (hk : 0<k) (hb : 0<b) (hab : b<a)

include hk in
theorem positive (i : Fin a) : 0 < OrdinaryUnequalLengthsR6.lengths k a b i :=
  OrdinaryUnequalLengthsR6.lengths_pos k a b hk i

def chosen : Weight (color (OrdinaryUnequalLengthsR6.lengths k a b)
    (shortest a (hb.trans hab))) :=
  ⟨1, ⟨⟨shortest a (hb.trans hab),
    ⟨0, positive k a b hk (shortest a (hb.trans hab))⟩⟩, by simp [color]⟩⟩

include hb hab in
theorem zero_ne_shortest : (⟨0,hb.trans hab⟩ : Fin a) ≠ shortest a (hb.trans hab) :=
  SourceUniformWeightEquivalenceR6.zero_ne_shortest a (hb.trans hab) (by omega)

def remaining : Weight (color (OrdinaryUnequalLengthsR6.lengths k a b)
    (shortest a (hb.trans hab))) :=
  ⟨0, ⟨⟨⟨0,hb.trans hab⟩, ⟨0,positive k a b hk ⟨0,hb.trans hab⟩⟩⟩,
    by simp [color,zero_ne_shortest a b hb hab]⟩⟩

def ofBool (d : Bool) : Weight (color (OrdinaryUnequalLengthsR6.lengths k a b)
    (shortest a (hb.trans hab))) :=
  match d with
  | false => remaining k a b hk hb hab
  | true => chosen k a b hk hb hab

@[simp] theorem ofBool_val (d : Bool) :
    (ofBool k a b hk hb hab d).val = if d then (1 : ℤ) else 0 := by
  cases d <;> rfl

def boolEquiv : Bool ≃ Weight (color (OrdinaryUnequalLengthsR6.lengths k a b)
    (shortest a (hb.trans hab))) where
  toFun := ofBool k a b hk hb hab
  invFun d := decide (d.val = 1)
  left_inv d := by cases d <;> simp [ofBool,remaining,chosen]
  right_inv d := by
    apply Subtype.ext
    rcases color_values (OrdinaryUnequalLengthsR6.lengths k a b)
      (shortest a (hb.trans hab)) d with hd | hd
    · simp [ofBool,remaining,chosen,hd]
    · simp [ofBool,remaining,chosen,hd]

def weightEquiv : Weight (color (OrdinaryUnequalLengthsR6.lengths k a b)
    (shortest a (hb.trans hab))) ≃ Bool := (boolEquiv k a b hk hb hab).symm

@[simp] theorem boolEquiv_val (d : Bool) :
    (boolEquiv k a b hk hb hab d).val = if d then (1 : ℤ) else 0 :=
  ofBool_val k a b hk hb hab d

@[simp] theorem weightEquiv_chosen :
    weightEquiv k a b hk hb hab (chosen k a b hk hb hab) = true := by
  simp [weightEquiv,boolEquiv,chosen]

@[simp] theorem weightEquiv_remaining :
    weightEquiv k a b hk hb hab (remaining k a b hk hb hab) = false := by
  simp [weightEquiv,boolEquiv,remaining]

namespace Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hn : 1 ≤ Fintype.card (Index (OrdinaryUnequalLengthsR6.lengths k a b)))
  (x : Fˣ)

theorem fiberOrbit_bool (d : Bool) :
    CenteredScalarFactorNormalizationR6.Linear.fiberOrbit F L
      (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a (hb.trans hab)) hn x
      (boolEquiv k a b hk hb hab d) =
    if d then fixedAlphabet (scalarFrobenius F L) _ hn (linearUnitsEquiv F L x)
      else fixedAlphabet (scalarFrobenius F L) _ hn 1 := by
  cases d <;> simp [CenteredScalarFactorNormalizationR6.Linear.fiberOrbit,boolEquiv_val]

end Linear

namespace Unitary
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (L : Type) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L] (e : K →ₐ[F] L)
  (x : normOneUnits F K hquad)

theorem fiberOrbit_bool (d : Bool) :
    CenteredScalarFactorNormalizationR6.Unitary.fiberOrbit F K hquad L e
      (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a (hb.trans hab))
      (positive k a b hk) x (boolEquiv k a b hk hb hab d) =
    if d then fixedAlphabet (inverseFrobenius F L) _
        (CenteredUnitaryTwoAlphabetExpressionR6.dimension_pos
          (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a (hb.trans hab)) (positive k a b hk))
        (unitaryUnitsEquiv F L K hquad e x)
      else fixedAlphabet (inverseFrobenius F L) _
        (CenteredUnitaryTwoAlphabetExpressionR6.dimension_pos
          (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a (hb.trans hab)) (positive k a b hk)) 1 := by
  cases d <;> simp [CenteredScalarFactorNormalizationR6.Unitary.fiberOrbit,boolEquiv_val]

end Unitary
end Feit.SourceUnequalWeightEquivalenceR6
