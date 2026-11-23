import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! Matrices over any extension commuting with the original SL are scalar.
Only coefficient-one transvections over the ORIGINAL field are needed;
no finite-field classification or absolute-irreducibility input is used. -/

noncomputable section
namespace Feit.StandardLinearAbsoluteCommutantR6
open Matrix

variable (I : Type*) [Fintype I] [DecidableEq I]
  (F L : Type*) [Field F] [Field L] (e : F →+* L)

theorem transvection_map (i j : I) (hij : i ≠ j) :
    ((SpecialLinearGroup.transvection hij (1:F) : SpecialLinearGroup I F) :
      Matrix I I F).map e = Matrix.transvection i j (1:L) := by
  change e.mapMatrix (1 + Matrix.single i j (1:F)) = 1 + Matrix.single i j (1:L)
  rw [map_add, map_one]
  change 1 + (Matrix.single i j (1:F)).map e = _
  rw [Matrix.map_single, map_one]

theorem commutant_eq_scalar (A : Matrix I I L)
    (hA : ∀ g : SpecialLinearGroup I F,
      A * (g : Matrix I I F).map e = (g : Matrix I I F).map e * A) :
    ∃ c : L, A = Matrix.scalar I c := by
  obtain ⟨c,hc⟩ := Matrix.mem_range_scalar_of_commute_single (M:=A) (by
    intro i j hij
    have ht := hA (SpecialLinearGroup.transvection hij (1:F))
    rw [transvection_map I F L e i j hij] at ht
    change Matrix.single i j (1:L) * A = A * Matrix.single i j (1:L)
    simpa [Matrix.transvection, mul_add, add_mul] using ht.symm)
  exact ⟨c,hc.symm⟩

theorem exists_noncommuting (A : Matrix I I L)
    (hA : ∀ c : L, A ≠ Matrix.scalar I c) :
    ∃ g : SpecialLinearGroup I F,
      A * (g : Matrix I I F).map e ≠ (g : Matrix I I F).map e * A := by
  by_contra! h
  obtain ⟨c,hc⟩ := commutant_eq_scalar I F L e A h
  exact hA c hc

end Feit.StandardLinearAbsoluteCommutantR6
