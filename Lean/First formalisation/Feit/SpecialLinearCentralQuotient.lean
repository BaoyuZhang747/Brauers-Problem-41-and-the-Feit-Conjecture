import Feit.MatrixNormCarrier
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! An actual central quotient of a special linear group introduces no new
central elements when the matrix dimension is nonzero in the field. The proof
uses traces of transvections, without a perfectness or simplicity input. -/

noncomputable section
namespace Feit.SpecialLinearCentralQuotient
open Matrix
open scoped commutatorElement

variable {n F : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Field F]

theorem center_preimage (C : Subgroup (SpecialLinearGroup n F)) [C.Normal]
    (hC : C ≤ Subgroup.center (SpecialLinearGroup n F))
    (hdim : (Fintype.card n : F) ≠ 0) :
    (Subgroup.center (SpecialLinearGroup n F ⧸ C)).comap (QuotientGroup.mk' C) =
      Subgroup.center (SpecialLinearGroup n F) := by
  ext a
  constructor
  · intro ha
    obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_transvectionStruct
      (M := (a : Matrix n n F)) (fun t => by
        let T : SpecialLinearGroup n F := t.toSpecialLinearGroup
        have hcomm : ⁅a, T⁆ ∈ C := by
          apply (QuotientGroup.eq_one_iff _).mp
          change QuotientGroup.mk' C ⁅a, T⁆ = 1
          rw [map_commutatorElement]
          apply commutatorElement_eq_one_iff_mul_comm.mpr
          exact (Subgroup.mem_center_iff.mp ha (QuotientGroup.mk' C T)).symm
        obtain ⟨r, _, hr⟩ := SpecialLinearGroup.mem_center_iff.mp (hC hcomm)
        have hr' : (⁅a, T⁆ : SpecialLinearGroup n F) =
            (scalar n r : Matrix n n F) := hr.symm
        have heq : ((a * T * a⁻¹ : SpecialLinearGroup n F) : Matrix n n F) =
            scalar n r * (T : Matrix n n F) := by
          rw [← hr', ← SpecialLinearGroup.coe_mul]
          exact congrArg (fun x : SpecialLinearGroup n F => (x : Matrix n n F))
            (by simp [commutatorElement_def, mul_assoc])
        have htrace : trace (T : Matrix n n F) = (Fintype.card n : F) := by
          change trace (1 + single t.i t.j t.c) = _
          simp [trace_single_eq_of_ne t.i t.j t.c t.hij]
        have he := congrArg Matrix.trace heq
        have hconj : trace ((a * T * a⁻¹ : SpecialLinearGroup n F) : Matrix n n F) =
            trace (T : Matrix n n F) := by
          exact trace_units_conj (SpecialLinearGroup.toGL a) (T : Matrix n n F)
        rw [hconj, htrace, scalar_apply, ← smul_eq_diagonal_mul, trace_smul, htrace] at he
        have hr1 : r = 1 := by
          apply mul_right_cancel₀ hdim
          simpa only [smul_eq_mul, one_mul] using he.symm
        have hcomm1 : ⁅a, T⁆ = 1 := by
          apply Subtype.ext
          simpa [hr1] using hr'
        have hmul := (commutatorElement_eq_one_iff_mul_comm.mp hcomm1).symm
        exact congrArg (fun x : SpecialLinearGroup n F => (x : Matrix n n F)) hmul)
    apply SpecialLinearGroup.mem_center_iff.mpr
    refine ⟨c, ?_, hc⟩
    have hdet := congrArg Matrix.det hc
    simpa using hdet
  · intro ha
    apply Subgroup.mem_center_iff.mpr
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective C q
    simpa only [← map_mul] using congrArg (QuotientGroup.mk' C)
      (Subgroup.mem_center_iff.mp ha g)

end Feit.SpecialLinearCentralQuotient
