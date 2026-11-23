import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
Adapted from Baoyu Zhang's ModularRep-Lean, commit
1623a626227f65670d035dbfa1170f07554ea2a8, under Apache-2.0.
Source: packages/ModularRep/ModularRep/ModularTraceSeparation.lean
SHA256: ee8a8986b56d161ce21956255de31acd44d240bbdbfe8b30ee0dea24f87bceb8
Changes: extract only the proved trace-surjectivity lemma; remove the unused bundled pairwise separation development.
The original license is retained in licenses/ModularRep-APACHE-2.0.txt.
Original attribution: the Lean companion to Baoyu Zhang (2026),
"On the inductive blockwise Alperin weight condition for type B and type C".
These adapted algebraic proofs introduce no external theorem assumptions.
-/

noncomputable section
namespace Feit.ModularTraceSeparation
variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W]

/-- Linear trace is onto even when the characteristic divides the dimension. -/
theorem linearMap_trace_surjective [FiniteDimensional k W] [Nontrivial W] :
    Function.Surjective (LinearMap.trace k W) := by
  let b := Module.Free.chooseBasis k W
  let _ : Nonempty (Module.Free.ChooseBasisIndex k W) :=
    Fintype.card_pos_iff.mp (by
      rw [← Module.finrank_eq_card_basis b]
      exact Module.finrank_pos)
  intro c
  obtain ⟨M, hM⟩ :=
    (Matrix.trace_surjective
      (n := Module.Free.ChooseBasisIndex k W) (R := k)) c
  refine ⟨Matrix.toLin b b M, ?_⟩
  rw [LinearMap.trace_eq_matrix_trace k b]
  simpa using hM

end Feit.ModularTraceSeparation
