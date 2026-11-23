import Feit.EvaluationMatrix
import Feit.ModularTraceRegularPart
import Feit.SimpleTraceLinearIndependence

/-!
Adapted from Baoyu Zhang's ModularRep-Lean, commit
1623a626227f65670d035dbfa1170f07554ea2a8, under Apache-2.0.
Source: packages/ModularRep/ModularRep/PrimeRegularEvaluationMatrix.lean
SHA256: 1428bdf5ddf6c656e5ad338963ee0155564d2c136b147c42528cd4bbc03e97e4
Changes: keep the generic prime-regular evaluation proof; specialize its endpoint to actual SimpleRepresentationClasses.Class, using the proved trace independence rather than a supplied independence premise.
The original license is retained in licenses/ModularRep-APACHE-2.0.txt.
Original attribution: the Lean companion to Baoyu Zhang (2026),
"On the inductive blockwise Alperin weight condition for type B and type C".
These adapted algebraic proofs introduce no external theorem assumptions.
-/

/-!
# Evaluation matrices on prime regular elements

This file combines the abstract evaluation matrix theorem with the fact that
modular traces depend only on the prime regular part of a group element.
-/

namespace Feit.PrimeRegularEvaluationMatrix

universe u v w

variable {k : Type u} {G : Type v} {ι : Type w}
variable [Field k] [Group G] [Finite G]
variable {p : ℕ}

/-- A finite linearly independent family of functions which depends only on
the `p`-regular part admits a nonsingular evaluation matrix on `p`-regular
elements. -/
theorem exists_primeRegular_evaluation_det_ne_zero
    [Fintype ι] [DecidableEq ι]
    (hp : p.Prime) (f : ι → G → k) (hf : LinearIndependent k f)
    (hregular : ∀ i g, f i g = f i (primeRegularPart hp g)) :
    ∃ x : ι → PrimeRegularElement (G := G) p,
      Matrix.det (fun i j ↦ f i (x j).1) ≠ 0 := by
  classical
  obtain ⟨y, hy⟩ :=
    EvaluationMatrix.exists_evaluation_det_ne_zero f hf
  let x : ι → PrimeRegularElement (G := G) p := fun j ↦
    ⟨primeRegularPart hp (y j), primeRegular_primeRegularPart hp (y j)⟩
  refine ⟨x, ?_⟩
  have hmatrix :
      (fun i j ↦ f i (x j).1) = (fun i j ↦ f i (y j)) := by
    funext i j
    exact (hregular i (y j)).symm
  rw [hmatrix]
  exact hy

/-- The actual finite family of simple modular representations has a
nonsingular trace matrix evaluated on actual prime-regular group elements. -/
theorem exists_simpleClass_character_evaluation_det_ne_zero
    {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    [CharP k p]
    [Fintype (SimpleRepresentationClasses.Class k G)]
    [DecidableEq (SimpleRepresentationClasses.Class k G)]
    (hp : p.Prime) :
    ∃ x : SimpleRepresentationClasses.Class k G → PrimeRegularElement (G := G) p,
      Matrix.det (fun i j ↦
        (SimpleRepresentationClasses.representation k G i).character (x j).val) ≠ 0 := by
  apply exists_primeRegular_evaluation_det_ne_zero hp
    (fun i ↦ (SimpleRepresentationClasses.representation k G i).character)
    SimpleTraceLinearIndependence.simpleModuleClass_character_linearIndependent
  intro i g
  exact Representation.character_eq_character_primeRegularPart hp
    (SimpleRepresentationClasses.representation k G i) g

end Feit.PrimeRegularEvaluationMatrix
