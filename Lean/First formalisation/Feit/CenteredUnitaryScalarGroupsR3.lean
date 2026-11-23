import Feit.CenteredUnitaryCorrectedGroupsR3
import Feit.CenteredUnitaryAmbientDeterminantR3

/-! Literal norm-one block scalars preserve every signed unitary filtration.
With a length-one block, every actual GU matrix factors as a determinant-one
unitary matrix times one of these scalars. No automorphism classification or
pair-stabilizer conclusion is an input. -/

noncomputable section
namespace Feit.CenteredUnitaryScalarGroupsR3
open CenteredUnitaryScalarCentralizerR3 CenteredUnitaryAmbientDeterminantR3
open CenteredUnitaryDeterminantR3 CenteredUnitaryTransvectionsR3
open CenteredUnitaryFiltrationR2 CenteredUnitaryCayleyR2 CenteredJordanSumR2
open CenteredBlockScalarCentralizerR3 WeightedMatrixFiltrationR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
    (c : S → normOneUnits F K hquad)

def scalarConjugation : MulAut (SourceMatrix K lengths)ˣ :=
  MulAut.conj (normOneScalarHom F K hquad lengths c)

@[simp] theorem scalarConjugation_val (u : (SourceMatrix K lengths)ˣ) :
    (scalarConjugation F K hquad lengths c u).val =
      (normOneScalarHom F K hquad lengths c).val * u.val *
        ((normOneScalarHom F K hquad lengths c)⁻¹).val := rfl

theorem conjugate_entry (X : SourceMatrix K lengths) (i j : Index lengths) :
    ((normOneScalarHom F K hquad lengths c).val * X *
      ((normOneScalarHom F K hquad lengths c)⁻¹).val) i j =
        ((c i.1).val : K) * X i j * (((c j.1).val)⁻¹ : Kˣ) := by
  change (blockScalar lengths (fun s => ((c s).val : K)) * X *
    blockScalar lengths (fun s => ((((c s).val)⁻¹ : Kˣ) : K))) i j = _
  rw [blockScalar_eq_diagonal, blockScalar_eq_diagonal]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem conjugate_mem_filtration_iff (a : ℤ) (X : SourceMatrix K lengths) :
    (normOneScalarHom F K hquad lengths c).val * X *
      ((normOneScalarHom F K hquad lengths c)⁻¹).val ∈ filtration K (weights lengths) a ↔
        X ∈ filtration K (weights lengths) a := by
  constructor
  · intro h i j hij
    have he := h i j hij
    rw [conjugate_entry] at he
    simpa only [mul_eq_zero, Units.ne_zero, false_or, or_false] using he
  · intro h i j hij
    rw [conjugate_entry, h i j hij, mul_zero, zero_mul]

theorem scalarConjugation_sub_one (u : (SourceMatrix K lengths)ˣ) :
    (scalarConjugation F K hquad lengths c u).val - 1 =
      (normOneScalarHom F K hquad lengths c).val * (u.val - 1) *
        ((normOneScalarHom F K hquad lengths c)⁻¹).val := by
  rw [scalarConjugation_val, mul_sub, sub_mul, mul_one, Units.mul_inv]

theorem scalarConjugation_trace (u : (SourceMatrix K lengths)ˣ) :
    Matrix.trace (shiftOperator lengths K *
      ((scalarConjugation F K hquad lengths c u).val - 1)) =
        Matrix.trace (shiftOperator lengths K * (u.val - 1)) := by
  have hc : shiftOperator lengths K * (normOneScalarHom F K hquad lengths c).val =
      (normOneScalarHom F K hquad lengths c).val * shiftOperator lengths K :=
    blockScalar_commutes lengths (fun s => ((c s).val : K))
  rw [scalarConjugation_sub_one, ← mul_assoc, ← mul_assoc, hc,
    mul_assoc (normOneScalarHom F K hquad lengths c).val, Matrix.trace_units_conj]

variable (hp : ∀ s, 0 < lengths s)

include hp in
theorem scalar_mem_unitary_iff (u : (SourceMatrix K lengths)ˣ) :
    scalarConjugation F K hquad lengths c u ∈ unitarySubgroup F K hquad lengths ↔
      u ∈ unitarySubgroup F K hquad lengths := by
  let B := unitarySubgroup F K hquad lengths
  let t := normOneScalarHom F K hquad lengths c
  have ht : t ∈ B := (normOneScalarHom_mem F K hquad lengths hp c).1
  change t * u * t⁻¹ ∈ B ↔ u ∈ B
  constructor
  · intro hu
    have h := B.mul_mem (B.mul_mem (B.inv_mem ht) hu) ht
    simpa only [inv_mul_cancel_left, mul_assoc, inv_mul_cancel, mul_one] using h
  · intro hu
    exact B.mul_mem (B.mul_mem ht hu) (B.inv_mem ht)

def scalarUnitary : MulAut (unitarySubgroup F K hquad lengths) :=
  FiniteHeisenbergIsomorphismR3.restriction _ _ (scalarConjugation F K hquad lengths c)
    (scalar_mem_unitary_iff F K hquad lengths c hp)

include hp in
theorem scalar_mem_filtration_iff (a : ℤ) (ha : 0 < a)
    (u : (SourceMatrix K lengths)ˣ) :
    scalarConjugation F K hquad lengths c u ∈ unitaryFiltration F K hquad lengths a ha ↔
      u ∈ unitaryFiltration F K hquad lengths a ha := by
  change (_ ∈ unitarySubgroup F K hquad lengths ∧ _) ↔
    (u ∈ unitarySubgroup F K hquad lengths ∧ _)
  rw [scalar_mem_unitary_iff F K hquad lengths c hp]
  apply and_congr_right
  intro _
  change (scalarConjugation F K hquad lengths c u).val - 1 ∈ filtration K (weights lengths) a ↔ u.val - 1 ∈ filtration K (weights lengths) a
  rw [scalarConjugation_sub_one, conjugate_mem_filtration_iff]

def scalarFiltration (a : ℤ) (ha : 0 < a) :
    MulAut (unitaryFiltration F K hquad lengths a ha) :=
  FiniteHeisenbergIsomorphismR3.restriction _ _ (scalarConjugation F K hquad lengths c)
    (scalar_mem_filtration_iff F K hquad lengths c hp a ha)

@[simp] theorem scalarFiltration_val (a : ℤ) (ha : 0 < a)
    (u : unitaryFiltration F K hquad lengths a ha) :
    (scalarFiltration F K hquad lengths c hp a ha u).val =
      scalarConjugation F K hquad lengths c u.val := rfl

theorem scalarConjugation_det (u : (SourceMatrix K lengths)ˣ) :
    (scalarConjugation F K hquad lengths c u).val.det = u.val.det := by
  rw [scalarConjugation_val, Matrix.det_mul, Matrix.det_mul, mul_right_comm]
  have ht : (normOneScalarHom F K hquad lengths c).val.det *
      ((normOneScalarHom F K hquad lengths c)⁻¹).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  rw [ht, one_mul]

include hp in
theorem scalar_mem_special_iff (u : (SourceMatrix K lengths)ˣ) :
    scalarConjugation F K hquad lengths c u ∈ specialUnitarySubgroup F K hquad lengths ↔
      u ∈ specialUnitarySubgroup F K hquad lengths := by
  rw [mem_specialUnitarySubgroup, mem_specialUnitarySubgroup, scalarConjugation_det]
  have hu := scalar_mem_unitary_iff F K hquad lengths c hp u
  rw [mem_unitarySubgroup, mem_unitarySubgroup] at hu
  rw [hu]
def scalarSpecialUnitary : MulAut (specialUnitarySubgroup F K hquad lengths) :=
  FiniteHeisenbergIsomorphismR3.restriction _ _ (scalarConjugation F K hquad lengths c)
    (scalar_mem_special_iff F K hquad lengths c hp)

include hp in
/-- The determinant-one factor and literal block coordinates are constructed
from the actual determinant of g and a length-one source block. -/
theorem exists_special_scalar_factor (s₀ : S) (h₀ : lengths s₀ = 1)
    (g : unitarySubgroup F K hquad lengths) :
    ∃ n : specialUnitarySubgroup F K hquad lengths,
      ∃ c : S → normOneUnits F K hquad,
        g.val = n.val * normOneScalarHom F K hquad lengths c := by
  obtain ⟨t, ht⟩ := determinant_surjective_of_length_one F K hquad lengths hp s₀ h₀
    (ambientDet F K hquad lengths g)
  obtain ⟨c, hc⟩ := exists_normOne_scalars F K hquad lengths hp t
  let n := g * (centralizerInclusion F K hquad lengths t)⁻¹
  have hn : ambientDet F K hquad lengths n = 1 := by
    change ambientDet F K hquad lengths (g * (centralizerInclusion F K hquad lengths t)⁻¹) = 1
    rw [map_mul, map_inv, ambientDet_centralizer F K hquad lengths hp, ht, mul_inv_cancel]
  have hnmem : n.val ∈ specialUnitarySubgroup F K hquad lengths := by
    rw [mem_specialUnitarySubgroup]
    refine ⟨(mem_unitarySubgroup F K hquad lengths n.val).mp n.property, ?_⟩
    exact congrArg (fun x : normOneUnits F K hquad => ((x.val : Kˣ) : K)) hn
  refine ⟨⟨n.val, hnmem⟩, c, ?_⟩
  change g.val = (g.val * t.val⁻¹) * normOneScalarHom F K hquad lengths c
  rw [hc, inv_mul_cancel_right]

end Feit.CenteredUnitaryScalarGroupsR3


