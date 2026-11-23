import Feit.Conductor
import Mathlib.FieldTheory.LinearDisjoint

/-! Actual compositum/intersection degree transport for the conductor
paragraph of `exc:e7-two-prime-carrier`. In particular, the relative degree
of an intersection with a finite Galois field divides the original relative
degree. No desired primary degree or field-containment conclusion is input. -/

noncomputable section
namespace Feit.CyclotomicIntersectionDegree

theorem linearDisjoint_over_intersection
    (A B : IntermediateField ℚ ℂ) [FiniteDimensional ℚ A] [FiniteDimensional ℚ B]
    [IsGalois ℚ A] :
    (IntermediateField.extendScalars (inf_le_left : A ⊓ B ≤ A)).LinearDisjoint
      (IntermediateField.extendScalars (inf_le_right : A ⊓ B ≤ B)) := by
  let I := A ⊓ B
  let A' := IntermediateField.extendScalars (inf_le_left : I ≤ A)
  let B' := IntermediateField.extendScalars (inf_le_right : I ≤ B)
  letI : FiniteDimensional ℚ A' := ‹FiniteDimensional ℚ A›
  letI : FiniteDimensional ℚ B' := ‹FiniteDimensional ℚ B›
  letI : FiniteDimensional I A' := FiniteDimensional.right ℚ I A'
  letI : FiniteDimensional I B' := FiniteDimensional.right ℚ I B'
  letI : IsGalois ℚ A' := ‹IsGalois ℚ A›
  letI : IsGalois I A' := IsGalois.tower_top_of_isGalois ℚ I A'
  apply IntermediateField.LinearDisjoint.of_inf_eq_bot
  rw [IntermediateField.extendScalars_inf]
  exact IntermediateField.extendScalars_self _

theorem relative_sup_degree_of_linearDisjoint
    {I A B : IntermediateField ℚ ℂ} [FiniteDimensional ℚ B]
    (hIA : I ≤ A) (hIB : I ≤ B)
    (hdisj : (IntermediateField.extendScalars hIA).LinearDisjoint
      (IntermediateField.extendScalars hIB)) :
    B.relfinrank (A ⊔ B) = I.relfinrank A := by
  have hIS : I ≤ A ⊔ B := hIA.trans le_sup_left
  have hrel : I.relfinrank (A ⊔ B) = I.relfinrank A * I.relfinrank B := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le hIS,
      IntermediateField.relfinrank_eq_finrank_of_le hIA,
      IntermediateField.relfinrank_eq_finrank_of_le hIB,
      ← IntermediateField.extendScalars_sup hIA hIB]
    exact hdisj.finrank_sup
  have hpos : 0 < I.relfinrank B := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le hIB]
    letI : FiniteDimensional ℚ (IntermediateField.extendScalars hIB) :=
      ‹FiniteDimensional ℚ B›
    letI : FiniteDimensional I (IntermediateField.extendScalars hIB) :=
      FiniteDimensional.right ℚ I _
    exact Module.finrank_pos
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [IntermediateField.relfinrank_mul_relfinrank hIB le_sup_right, hrel, mul_comm]

/-- The exact relative compositum degree, retaining the actual intersection. -/
theorem relative_sup_degree
    (A B : IntermediateField ℚ ℂ) [FiniteDimensional ℚ A] [FiniteDimensional ℚ B]
    [IsGalois ℚ A] :
    B.relfinrank (A ⊔ B) = (A ⊓ B).relfinrank A :=
  relative_sup_degree_of_linearDisjoint inf_le_left inf_le_right
    (linearDisjoint_over_intersection A B)

/-- Passing from K ≤ F to intersections with an actual finite Galois field A
preserves relative degree divisibility. F itself need not be Galois. -/
theorem intersection_relative_degree_dvd
    (A K F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ A]
    [FiniteDimensional ℚ K] [IsGalois ℚ A] (hKF : K ≤ F) :
    (A ⊓ K).relfinrank (A ⊓ F) ∣ K.relfinrank F := by
  have hIG : A ⊓ K ≤ A ⊓ F := inf_le_inf_left A hKF
  have hdisj := (linearDisjoint_over_intersection A K).of_le_left
    (show IntermediateField.extendScalars hIG ≤
      IntermediateField.extendScalars (inf_le_left : A ⊓ K ≤ A) from fun _ hx => hx.1)
  have hrel := relative_sup_degree_of_linearDisjoint hIG
    (inf_le_right : A ⊓ K ≤ K) hdisj
  rw [← hrel]
  exact ⟨_, (IntermediateField.relfinrank_mul_relfinrank le_sup_right
    (sup_le inf_le_right hKF)).symm⟩

theorem intersection_relative_degree_dvd_bound
    (A K F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ A]
    [FiniteDimensional ℚ K] [IsGalois ℚ A] (hKF : K ≤ F)
    {L : ℕ} (hdegree : K.relfinrank F ∣ L) :
    (A ⊓ K).relfinrank (A ⊓ F) ∣ L :=
  (intersection_relative_degree_dvd A K F hKF).trans hdegree

end Feit.CyclotomicIntersectionDegree
