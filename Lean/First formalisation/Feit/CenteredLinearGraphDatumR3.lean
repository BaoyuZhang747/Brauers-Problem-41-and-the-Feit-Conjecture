import Feit.GradedMatrixDatumGraphR3
import Feit.CenteredUnitaryDatumCorrectionR3

/-! The source graph automorphism has an explicit transporter of the
literal centered graded datum over the original coefficient field. A
length-one string permits determinant-one correction in that same field;
neither geometric conjugacy nor a Lang theorem is a premise. -/

noncomputable section
namespace Feit.CenteredLinearGraphDatumR3
open GradedMatrixDatumActionR3 GradedMatrixDatumGraphR3 CenteredJordanSumR2
open CenteredUnitaryDatumCorrectionR3 CenteredCentralizerDeterminantR3

variable (K : Type*) [Field K] {S : Type*} [Fintype S] [DecidableEq S]
    (lengths : S → ℕ)

/-- The explicit signed reversal conjugates the actual graph-transformed
datum back to the original datum. -/
theorem graphUnit_smul_graph_sourceDatum :
    CenteredGraphConjugacyR3.graphUnit (K := K) lengths • graph (sourceDatum K lengths) =
      sourceDatum K lengths := by
  apply Datum.ext
  · funext a
    change (CenteredGraphConjugacyR3.graphUnit (K := K) lengths).val *
      (weightProjector K (Index lengths) (weights lengths) (-a)).transpose *
      (CenteredGraphConjugacyR3.graphUnit (K := K) lengths).inv =
        weightProjector K (Index lengths) (weights lengths) a
    have ht : (weightProjector K (Index lengths) (weights lengths) (-a)).transpose =
        weightProjector K (Index lengths) (weights lengths) (-a) := by
      simp [weightProjector]
    rw [ht]
    simpa only [neg_neg, CenteredGraphConjugacyR3.weightProjector, weightProjector] using
      (CenteredGraphConjugacyR3.graph_conjugates_weightProjector (K := K) lengths (-a))
  · exact CenteredGraphConjugacyR3.graph_conjugates_shift lengths

theorem graphUnit_inv_smul_sourceDatum :
    (CenteredGraphConjugacyR3.graphUnit (K := K) lengths)⁻¹ • sourceDatum K lengths =
      graph (sourceDatum K lengths) := by
  calc
    _ = (CenteredGraphConjugacyR3.graphUnit (K := K) lengths)⁻¹ •
        (CenteredGraphConjugacyR3.graphUnit (K := K) lengths • graph (sourceDatum K lengths)) :=
      congrArg ((CenteredGraphConjugacyR3.graphUnit (K := K) lengths)⁻¹ • ·)
        (graphUnit_smul_graph_sourceDatum K lengths).symm
    _ = _ := inv_smul_smul _ _

theorem source_stabilizer_determinant_surjective (hl : Function.Injective lengths)
    (hp : ∀ s, 0 < lengths s) (s₀ : S) (h₀ : lengths s₀ = 1) :
    Function.Surjective ((unitDet (K := K) lengths).comp
      (MulAction.stabilizer (Matrix (Index lengths) (Index lengths) K)ˣ
        (sourceDatum K lengths)).subtype) := by
  intro a
  obtain ⟨u, hg, hc, hd⟩ := determinant_surjective_of_length_one lengths hl hp s₀ h₀ a
  have hu : u ∈ MulAction.stabilizer (Matrix (Index lengths) (Index lengths) K)ˣ
      (sourceDatum K lengths) :=
    (mem_stabilizer_datum_iff K (Index lengths) (weights lengths) (shiftOperator lengths K) u).mpr
      ⟨hg, hc⟩
  exact ⟨⟨u, hu⟩, hd⟩

/-- An actual determinant-one graph conjugator over the original field,
with all transporter and stabilizer-image facts proved internally. -/
theorem exists_determinant_one_graph_conjugator (hl : Function.Injective lengths)
    (hp : ∀ s, 0 < lengths s) (s₀ : S) (h₀ : lengths s₀ = 1) :
    ∃ u : (Matrix (Index lengths) (Index lengths) K)ˣ,
      u.val.det = 1 ∧ u • graph (sourceDatum K lengths) = sourceDatum K lengths := by
  obtain ⟨v, hv⟩ := StabilizerDeterminantCorrectionR3.exists_kernel_transporter
    (unitDet (K := K) lengths) (sourceDatum K lengths) (graph (sourceDatum K lengths))
    (source_stabilizer_determinant_surjective K lengths hl hp s₀ h₀)
    (CenteredGraphConjugacyR3.graphUnit (K := K) lengths)⁻¹
    (graphUnit_inv_smul_sourceDatum K lengths)
  refine ⟨v.val⁻¹, ?_, ?_⟩
  · have hd : unitDet lengths v.val = 1 := v.property
    have hi : unitDet lengths (v.val⁻¹) = 1 := by rw [map_inv, hd, inv_one]
    exact congrArg (fun x : Kˣ => (x : K)) hi
  · calc
      _ = v.val⁻¹ • (v.val • sourceDatum K lengths) := congrArg (v.val⁻¹ • ·) hv.symm
      _ = _ := inv_smul_smul _ _

end Feit.CenteredLinearGraphDatumR3
