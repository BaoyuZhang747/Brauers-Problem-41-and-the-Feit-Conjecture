import Feit.CenteredUnitaryFiltrationR2
import Feit.WeightedUnipotentSpecialLinearR2
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
Explicit determinant-one transvections for the actual signed Hermitian form.
The coefficient is constructed from the quadratic field and the actual form;
in particular neither odd characteristic nor a supplied nonzero skew scalar
is required. Opposite transvections give a direct noncommutation witness.
-/

noncomputable section
namespace Feit.CenteredUnitaryTransvectionsR3

open QuadraticFiniteFieldTraceOneR2 SignedHermitianStringCoefficientsR2
open CenteredStringHermitianR2 CenteredUnitaryCayleyR2 CenteredUnitaryFiltrationR2
open WeightedReversalHermitianR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

/-- The actual determinant-one subgroup preserving the signed source form. -/
def specialUnitarySubgroup : Subgroup (SourceMatrix K lengths)ˣ :=
  unitarySubgroup F K hquad lengths ⊓
    (Units.map (Matrix.detMonoidHom : SourceMatrix K lengths →* K)).ker

theorem mem_specialUnitarySubgroup (u : (SourceMatrix K lengths)ˣ) :
    u ∈ specialUnitarySubgroup F K hquad lengths ↔
      IsHUnitary F K hquad lengths u.val ∧ Matrix.det u.val = 1 := by
  simp only [specialUnitarySubgroup, Subgroup.mem_inf, mem_unitarySubgroup,
    MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, Matrix.coe_detMonoidHom,
    Units.val_one]

/-- A constructed coefficient for the transvection from i to its reversal. -/
def transvectionCoefficient (i : CenteredJordanSumR2.Index lengths) : K :=
  skewCoefficient F K hquad * coefficients F K hquad lengths i

omit [Fintype S] [DecidableEq S] in
theorem transvectionCoefficient_ne_zero (i : CenteredJordanSumR2.Index lengths) :
    transvectionCoefficient F K hquad lengths i ≠ 0 :=
  mul_ne_zero (skewCoefficient_ne_zero F K hquad)
    (coefficients_ne_zero F K hquad lengths i)

/-- The endpoint matrix unit is genuinely skew for the original Hermitian form. -/
theorem transvection_single_skew (i j : CenteredJordanSumR2.Index lengths)
    (hrev : reversal lengths i = j) :
    IsHSkew F K hquad lengths
      (Matrix.single i j (transvectionCoefficient F K hquad lengths i)) := by
  have hrev' : reversal lengths j = i := by
    rw [← hrev, reversal_involutive]
  ext k l
  rw [sourceAdjoint, adjoint_apply _ _ _ (reversal_involutive lengths)]
  by_cases h : k = i ∧ l = j
  · rcases h with ⟨rfl, rfl⟩
    simp only [hrev, hrev', Matrix.single_apply_same, Matrix.neg_apply,
      transvectionCoefficient, map_mul, skewCoefficient_sigma, coefficients_sigma]
    field_simp [coefficients_ne_zero F K hquad lengths l]
  · have h' : ¬ (i = reversal lengths l ∧ j = reversal lengths k) := by
      rintro ⟨hi, hj⟩
      apply h
      constructor
      · have hh := congrArg (reversal lengths) hj
        simpa only [hrev', reversal_involutive lengths k] using hh.symm
      · have hh := congrArg (reversal lengths) hi
        simpa only [hrev, reversal_involutive lengths l] using hh.symm
    have h'' : ¬ (i = k ∧ j = l) := fun he => h ⟨he.1.symm, he.2.symm⟩
    simp only [Matrix.single_apply, if_neg h', map_zero, mul_zero, zero_mul,
      Matrix.neg_apply, if_neg h'', neg_zero]

theorem transvection_isHUnitary (i j : CenteredJordanSumR2.Index lengths)
    (hne : i ≠ j) (hrev : reversal lengths i = j) :
    IsHUnitary F K hquad lengths
      (1 + Matrix.single i j (transvectionCoefficient F K hquad lengths i)) := by
  let := matrixStarRing F K hquad lengths
  let x := Matrix.single i j (transvectionCoefficient F K hquad lengths i)
  have hx : x * x = 0 := Matrix.single_mul_single_of_ne _ _ _ _ hne.symm _
  have hs : star x = -x := transvection_single_skew F K hquad lengths i j hrev
  change star (1 + x) * (1 + x) = 1 ∧ (1 + x) * star (1 + x) = 1
  rw [star_add, star_one, hs]
  constructor <;> calc
    _ = 1 - x * x := by noncomm_ring
    _ = 1 := by rw [hx, sub_zero]

/-- The literal matrix transvection, as an element of the actual SU subgroup. -/
def transvection (i j : CenteredJordanSumR2.Index lengths)
    (hne : i ≠ j) (hrev : reversal lengths i = j) :
    specialUnitarySubgroup F K hquad lengths := by
  let t := Matrix.SpecialLinearGroup.transvection hne
    (transvectionCoefficient F K hquad lengths i)
  refine ⟨Matrix.SpecialLinearGroup.toGL t, ?_⟩
  rw [mem_specialUnitarySubgroup]
  exact ⟨transvection_isHUnitary F K hquad lengths i j hne hrev, t.property⟩

@[simp] theorem transvection_val (i j : CenteredJordanSumR2.Index lengths)
    (hne : i ≠ j) (hrev : reversal lengths i = j) :
    (transvection F K hquad lengths i j hne hrev).val.val =
      1 + Matrix.single i j (transvectionCoefficient F K hquad lengths i) := rfl

/-- Opposite actual SU transvections do not commute, in any characteristic. -/
theorem transvection_mul_opposite_ne (i j : CenteredJordanSumR2.Index lengths)
    (hne : i ≠ j) (hrev : reversal lengths i = j)
    (hrev' : reversal lengths j = i) :
    transvection F K hquad lengths i j hne hrev *
        transvection F K hquad lengths j i hne.symm hrev' ≠
      transvection F K hquad lengths j i hne.symm hrev' *
        transvection F K hquad lengths i j hne hrev := by
  intro h
  have he := congrArg
    (fun g : specialUnitarySubgroup F K hquad lengths => g.val.val i i) h
  change ((1 + Matrix.single i j (transvectionCoefficient F K hquad lengths i)) *
    (1 + Matrix.single j i (transvectionCoefficient F K hquad lengths j))) i i =
    ((1 + Matrix.single j i (transvectionCoefficient F K hquad lengths j)) *
    (1 + Matrix.single i j (transvectionCoefficient F K hquad lengths i))) i i at he
  simp only [mul_add, add_mul, one_mul, mul_one, Matrix.single_mul_single_same,
    Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply_same,
    Matrix.single_apply_of_row_ne hne.symm, Matrix.single_apply_of_col_ne _ _ hne.symm,
    add_zero, zero_add] at he
  have hz : transvectionCoefficient F K hquad lengths i *
      transvectionCoefficient F K hquad lengths j = 0 := by linear_combination he
  exact mul_ne_zero (transvectionCoefficient_ne_zero F K hquad lengths i)
    (transvectionCoefficient_ne_zero F K hquad lengths j) hz

theorem transvection_not_mem_center (i j : CenteredJordanSumR2.Index lengths)
    (hne : i ≠ j) (hrev : reversal lengths i = j) :
    transvection F K hquad lengths i j hne hrev ∉
      Subgroup.center (specialUnitarySubgroup F K hquad lengths) := by
  have hrev' : reversal lengths j = i := by rw [← hrev, reversal_involutive]
  intro h
  exact transvection_mul_opposite_ne F K hquad lengths i j hne hrev hrev'
    ((Subgroup.mem_center_iff.mp h) (transvection F K hquad lengths j i hne.symm hrev')).symm

end Feit.CenteredUnitaryTransvectionsR3
