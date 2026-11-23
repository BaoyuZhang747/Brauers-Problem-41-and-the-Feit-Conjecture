import Feit.CenteredUnitaryTraceSurjectivityR2
import Feit.CenteredUnitaryFilteredCayleyR2
import Feit.WeightedUnipotentTraceCharacterR2

/-! The actual base-field trace homomorphism on the signed unitary U_2.
Cayley leading terms put its values in F without taking a field trace K/F.
Actual homogeneous skew matrices and the inverse Cayley map prove that it
is onto whenever a string has length at least two. -/

noncomputable section
namespace Feit.CenteredUnitaryTraceHomR2
open QuadraticFiniteFieldTraceOneR2 QuadraticFrobeniusDescentR2
open CenteredStringHermitianR2 CenteredUnitaryCayleyR2 CenteredUnitaryFiltrationR2
open MatrixWeightTracePairingR2 WeightedMatrixFiltrationR2 WeightedTraceFunctionalR2
open AllCharacteristicCayleyR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

abbrev second := unitaryFiltration F K hquad lengths 2 (by decide)

/-- Restriction of the already proved actual K-valued trace group homomorphism. -/
def ambientTraceHom : second F K hquad lengths →* Multiplicative K :=
  (WeightedUnipotentTraceCharacterR2.traceHom (CenteredJordanSumR2.weights lengths)
    (CenteredJordanSumR2.shiftOperator lengths K) (CenteredJordanSumR2.shiftOperator_mem_grade lengths K)).comp
      (Subgroup.inclusion (show unitaryFiltration F K hquad lengths 2 (by decide) ≤
        WeightedUnipotentSubgroupsR2.unitSubgroup K (CenteredJordanSumR2.weights lengths) 2
          (by decide) from inf_le_right))

@[simp] theorem ambientTraceHom_apply (u : second F K hquad lengths) :
    (ambientTraceHom F K hquad lengths u).toAdd =
      Matrix.trace (CenteredJordanSumR2.shiftOperator lengths K * (u.val.val - 1)) := rfl

theorem trace_mem_range (u : second F K hquad lengths) :
    Matrix.trace (CenteredJordanSumR2.shiftOperator lengths K * (u.val.val - 1)) ∈
      Set.range (algebraMap F K) := by
  let w := CenteredJordanSumR2.weights lengths
  let D := CenteredJordanSumR2.shiftOperator lengths K
  have hu : u.val.val - 1 ∈ filtration K w 2 := u.property.2
  have hnil := isNilpotent_of_positive_filtration w 2 (by decide) (u.val.val - 1) hu
  have hskew := sourceCayley_skew F K hquad lengths u.val.val hnil
    ((mem_unitaryFiltration F K hquad lengths 2 (by decide) u.val).mp u.property).1
  have herr := sourceCayley_error_mem_filtration F K hquad lengths 2 (by decide) u
  have heq := traceAgainst_eq_of_sub_mem w (-2) 4 (by decide) D
    (sourceCayley F K hquad lengths u.val.val) (u.val.val - 1)
    (CenteredJordanSumR2.shiftOperator_mem_grade lengths K) herr
  apply fixed_mem_range F K hquad
  change sigma F K hquad (traceAgainst D (u.val.val - 1)) = traceAgainst D (u.val.val - 1)
  rw [← heq]
  exact WeightedHermitianGradeR2.skew_trace_fixed (sigma F K hquad)
    (reversal lengths) (coefficients F K hquad lengths) (reversal_involutive lengths)
    (coefficients_ne_zero F K hquad lengths) D (sourceCayley F K hquad lengths u.val.val)
    (source_shift_skew F K hquad lengths) hskew

/-- The unique base scalar mapping to the unchanged matrix trace. -/
def traceValue (u : second F K hquad lengths) : F :=
  (trace_mem_range F K hquad lengths u).choose

@[simp] theorem algebraMap_traceValue (u : second F K hquad lengths) :
    algebraMap F K (traceValue F K hquad lengths u) =
      Matrix.trace (CenteredJordanSumR2.shiftOperator lengths K * (u.val.val - 1)) :=
  (trace_mem_range F K hquad lengths u).choose_spec

/-- The source scalar homomorphism on the actual signed unitary U_2. -/
def traceHom : second F K hquad lengths →* Multiplicative F where
  toFun u := Multiplicative.ofAdd (traceValue F K hquad lengths u)
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply (algebraMap F K).injective
    change algebraMap F K (traceValue F K hquad lengths 1) = algebraMap F K 0
    rw [algebraMap_traceValue, map_zero]
    exact congrArg Multiplicative.toAdd (ambientTraceHom F K hquad lengths).map_one
  map_mul' u v := by
    apply Multiplicative.toAdd.injective
    apply (algebraMap F K).injective
    change algebraMap F K (traceValue F K hquad lengths (u * v)) =
      algebraMap F K (traceValue F K hquad lengths u + traceValue F K hquad lengths v)
    rw [map_add, algebraMap_traceValue, algebraMap_traceValue, algebraMap_traceValue]
    exact congrArg Multiplicative.toAdd ((ambientTraceHom F K hquad lengths).map_mul u v)

@[simp] theorem algebraMap_traceHom (u : second F K hquad lengths) :
    algebraMap F K (traceHom F K hquad lengths u).toAdd =
      Matrix.trace (CenteredJordanSumR2.shiftOperator lengths K * (u.val.val - 1)) :=
  algebraMap_traceValue F K hquad lengths u

/-- Every base-field scalar is attained on the genuine unitary U_2.
The witness is the constructed inverse Cayley image of an actual rational
homogeneous skew matrix. -/
theorem traceHom_surjective (hsupport : ∃ s, 2 ≤ lengths s) :
    Function.Surjective (traceHom F K hquad lengths) := by
  intro a
  obtain ⟨X, hX, hskew, htrace⟩ :=
    CenteredUnitaryTraceSurjectivityR2.exists_homogeneous_skew_trace
      F K hquad lengths hsupport a.toAdd
  have hfil := grade_le_filtration (CenteredJordanSumR2.weights lengths) 2 2 le_rfl hX
  have hskew' : IsHSkew F K hquad lengths X := hskew
  let u := uncayleyUnitInFiltration F K hquad lengths 2 (by decide) X hfil hskew'
  refine ⟨u, ?_⟩
  apply Multiplicative.toAdd.injective
  apply (algebraMap F K).injective
  rw [algebraMap_traceHom]
  change Matrix.trace (CenteredJordanSumR2.shiftOperator lengths K *
    ((uncayleyUnitInFiltration F K hquad lengths 2 (by decide) X hfil hskew').val.val - 1)) = _
  rw [uncayleyUnitInFiltration_val]
  have heq := traceAgainst_eq_of_sub_mem (CenteredJordanSumR2.weights lengths) (-2) 4
    (by decide) (CenteredJordanSumR2.shiftOperator lengths K)
    (sourceUncayley F K hquad lengths X - 1) X
    (CenteredJordanSumR2.shiftOperator_mem_grade lengths K)
    (sourceUncayley_error_mem_filtration F K hquad lengths 2 (by decide) X hfil)
  exact heq.trans htrace

/-- The source trace homomorphism vanishes on the actual third filtration. -/
theorem traceHom_eq_one_of_third (u : second F K hquad lengths)
    (hu : u.val.val - 1 ∈ filtration K (CenteredJordanSumR2.weights lengths) 3) :
    traceHom F K hquad lengths u = 1 := by
  apply Multiplicative.toAdd.injective
  apply (algebraMap F K).injective
  change algebraMap F K (traceHom F K hquad lengths u).toAdd = algebraMap F K 0
  rw [algebraMap_traceHom, map_zero]
  exact traceAgainst_eq_zero_of_filtration (CenteredJordanSumR2.weights lengths) (-2) 3
    (by decide) (CenteredJordanSumR2.shiftOperator lengths K) (u.val.val - 1)
    (CenteredJordanSumR2.shiftOperator_mem_grade lengths K) hu

end Feit.CenteredUnitaryTraceHomR2

namespace Feit.UniformStaircaseLengthsR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)

/-- The literal descending uniform staircase has every base-field trace
value on its actual signed unitary U_2. -/
theorem unitary_traceHom_surjective (k a : ℕ) (hk : 2 ≤ k) (ha : 1 ≤ a) :
    Function.Surjective (CenteredUnitaryTraceHomR2.traceHom F K hquad (lengths k a)) :=
  CenteredUnitaryTraceHomR2.traceHom_surjective F K hquad (lengths k a)
    (contains_nontrivial_string k a hk ha)

end Feit.UniformStaircaseLengthsR2
