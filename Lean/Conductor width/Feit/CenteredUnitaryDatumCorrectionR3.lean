import Feit.GradedMatrixDatumActionR3
import Feit.CenteredUnitaryAmbientDeterminantR3
import Feit.StabilizerDeterminantCorrectionR3

/-! The actual integer-graded Jordan datum, its genuine signed-unitary
stabilizer, and determinant-one correction of a given unitary transporter.
No ambient geometric conjugacy, algebraic connectedness or Lang theorem
is assumed to construct a transporter; the initial transporter is explicit. -/

noncomputable section
namespace Feit.CenteredUnitaryDatumCorrectionR3
open GradedMatrixDatumActionR3 CenteredJordanSumR2 WeightedMatrixFiltrationR2
open CenteredUnitaryFiltrationR2 CenteredUnitaryScalarCentralizerR3
open CenteredUnitaryAmbientDeterminantR3 CenteredUnitaryDeterminantR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

/-- The actual centered integer grading and the literal Jordan lowering matrix. -/
def sourceDatum : Datum K (Index lengths) :=
  datum K (Index lengths) (weights lengths) (shiftOperator lengths K)

/-- Nilpotence of the actual operator follows from its proved negative grade. -/
theorem sourceDatum_operator_nilpotent : IsNilpotent (sourceDatum K lengths).operator := by
  apply isNilpotent_of_positive_filtration (fun i => -weights lengths i) 2 (by decide)
  intro i j hij
  change -weights lengths i - -weights lengths j < 2 at hij
  exact shiftOperator_mem_grade lengths K i j (by omega)

theorem mem_stabilizer_sourceDatum_iff (u : unitarySubgroup F K hquad lengths) :
    u ∈ MulAction.stabilizer (unitarySubgroup F K hquad lengths) (sourceDatum K lengths) ↔
      u.val.val ∈ MatrixWeightTracePairingR2.grade K (weights lengths) 0 ∧
        shiftOperator lengths K * u.val.val = u.val.val * shiftOperator lengths K := by
  change u.val ∈ MulAction.stabilizer (Matrix (Index lengths) (Index lengths) K)ˣ
    (datum K (Index lengths) (weights lengths) (shiftOperator lengths K)) ↔ _
  exact mem_stabilizer_datum_iff K (Index lengths) (weights lengths) (shiftOperator lengths K) u.val

/-- The concrete centralizer viewed as an actual subgroup of the full unitary group. -/
def centralizerSubgroup : Subgroup (unitarySubgroup F K hquad lengths) :=
  (unitaryCentralizer F K hquad lengths).subgroupOf (unitarySubgroup F K hquad lengths)

@[simp] theorem mem_centralizerSubgroup (u : unitarySubgroup F K hquad lengths) :
    u ∈ centralizerSubgroup F K hquad lengths ↔
      u.val ∈ unitaryCentralizer F K hquad lengths := Iff.rfl

/-- Exact stabilizer equality for the actual action on integer-graded data. -/
theorem stabilizer_eq_centralizer (hl : Function.Injective lengths)
    (hp : ∀ s, 0 < lengths s) :
    MulAction.stabilizer (unitarySubgroup F K hquad lengths) (sourceDatum K lengths) =
      centralizerSubgroup F K hquad lengths := by
  ext u
  rw [mem_stabilizer_sourceDatum_iff, mem_centralizerSubgroup,
    mem_unitaryCentralizer_iff F K hquad lengths hl hp u.val]
  exact ⟨fun h => ⟨(mem_unitarySubgroup F K hquad lengths u.val).mp u.property, h⟩,
    fun h => h.2⟩

/-- An actual length-one block proves the determinant map of this actual
stabilizer is onto, with witnesses supplied by norm-one scalar blocks. -/
theorem stabilizer_determinant_surjective (hl : Function.Injective lengths)
    (hp : ∀ s, 0 < lengths s) (s₀ : S) (h₀ : lengths s₀ = 1) :
    Function.Surjective ((ambientDet F K hquad lengths).comp
      (MulAction.stabilizer (unitarySubgroup F K hquad lengths) (sourceDatum K lengths)).subtype) := by
  intro a
  obtain ⟨u, hu⟩ := determinant_surjective_of_length_one F K hquad lengths hp s₀ h₀ a
  have hmem : centralizerInclusion F K hquad lengths u ∈
      MulAction.stabilizer (unitarySubgroup F K hquad lengths) (sourceDatum K lengths) := by
    rw [stabilizer_eq_centralizer F K hquad lengths hl hp]
    exact u.property
  exact ⟨⟨centralizerInclusion F K hquad lengths u, hmem⟩, hu⟩

/-- A given actual unitary transporter of the source datum has a genuine
determinant-kernel correction, with no stabilizer-fixing premise remaining. -/
theorem exists_kernel_transporter (hl : Function.Injective lengths)
    (hp : ∀ s, 0 < lengths s) (s₀ : S) (h₀ : lengths s₀ = 1)
    (target : Datum K (Index lengths)) (g : unitarySubgroup F K hquad lengths)
    (hg : g • sourceDatum K lengths = target) :
    ∃ n : (ambientDet F K hquad lengths).ker, (n : unitarySubgroup F K hquad lengths) •
      sourceDatum K lengths = target :=
  StabilizerDeterminantCorrectionR3.exists_kernel_transporter
    (ambientDet F K hquad lengths) (sourceDatum K lengths) target
    (stabilizer_determinant_surjective F K hquad lengths hl hp s₀ h₀) g hg

/-- The corrected element is an actual signed-unitary matrix of determinant one. -/
theorem exists_determinant_one_transporter (hl : Function.Injective lengths)
    (hp : ∀ s, 0 < lengths s) (s₀ : S) (h₀ : lengths s₀ = 1)
    (target : Datum K (Index lengths)) (g : unitarySubgroup F K hquad lengths)
    (hg : g • sourceDatum K lengths = target) :
    ∃ n : unitarySubgroup F K hquad lengths,
      n.val.val.det = 1 ∧ n • sourceDatum K lengths = target := by
  obtain ⟨n, hn⟩ := exists_kernel_transporter F K hquad lengths hl hp s₀ h₀ target g hg
  refine ⟨n.val, ?_, hn⟩
  have he := congrArg (fun a : normOneUnits F K hquad => (a.val : K)) n.property
  exact he

end Feit.CenteredUnitaryDatumCorrectionR3
