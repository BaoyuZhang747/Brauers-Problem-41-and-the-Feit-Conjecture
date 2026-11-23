import Feit.ConductorWidthUnitaryHGroup
import Feit.ConductorWidthUnitaryRestriction

/-! Explicit rank-three unitriangular Heisenberg matrices over the original
quadratic field. The reversing Hermitian form is preserved and determinant
is one. The identity-Gram change of basis is a separate construction. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthUnitaryHeisenberg
open ConductorWidthUnitary QuadraticFiniteFieldTraceOneR2

variable (q : ℕ) [Fact q.Prime]

abbrev frob := sigma (ZMod q) (QuadraticField q) (quadratic_degree q)
abbrev castF := algebraMap (ZMod q) (QuadraticField q)

@[simp] theorem frob_frob (a : QuadraticField q) : frob q (frob q a) = a :=
  sigma_involutive (ZMod q) (QuadraticField q) (quadratic_degree q) a

private def normChoice : normOne q :=
  (StandardUnitaryGraphNonInnerR7.normOne_exists_square_ne_one
    (ZMod q) (QuadraticField q) (quadratic_degree q)).choose

private theorem normChoice_square : ((normChoice q).val : QuadraticField q) ^ 2 ≠ 1 :=
  (StandardUnitaryGraphNonInnerR7.normOne_exists_square_ne_one
    (ZMod q) (QuadraticField q) (quadratic_degree q)).choose_spec

def anti : QuadraticField q := (normChoice q).val - frob q (normChoice q).val

theorem frob_anti : frob q (anti q) = -anti q := by
  rw [anti, map_sub, sigma_involutive]
  ring

theorem anti_ne_zero : anti q ≠ 0 := by
  intro hz
  have he : ((normChoice q).val : QuadraticField q) = frob q (normChoice q).val :=
    sub_eq_zero.mp hz
  have hn := (CenteredUnitaryScalarCentralizerR3.mem_normOneUnits
    (ZMod q) (QuadraticField q) (quadratic_degree q) (normChoice q).val).mp
      (normChoice q).property
  apply normChoice_square q
  rw [← he] at hn
  simpa only [pow_two] using hn

@[simp] theorem frob_cast (a : ZMod q) : frob q (castF q a) = castF q a :=
  (frob q).commutes a

def entryA (u : H q) : QuadraticField q := castF q u.x + anti q / 2 * castF q u.y
def entryB (u : H q) : QuadraticField q :=
  anti q * (castF q u.z - castF q u.x * castF q u.y / 2) -
    entryA q u * frob q (entryA q u) / 2

theorem entryA_mul (u v : H q) : entryA q (u * v) = entryA q u + entryA q v := by
  simp only [entryA, mul_x, mul_y, map_add]
  ring

theorem frob_entryA (u : H q) : frob q (entryA q u) =
    castF q u.x - anti q / 2 * castF q u.y := by
  simp only [entryA, map_add, map_mul, map_div₀, frob_anti, frob_cast, map_ofNat]
  ring

theorem entryB_mul (hq : Admissible q) (u v : H q) :
    entryB q (u * v) = entryB q u + entryB q v - entryA q u * frob q (entryA q v) := by
  simp only [entryB, entryA, mul_x, mul_y, mul_z, map_add, map_mul,
    map_div₀, frob_anti, frob_cast, map_ofNat]
  field_simp [two_ne_zero q hq]
  ring

theorem entryB_hermitian (hq : Admissible q) (u : H q) :
    entryB q u + frob q (entryB q u) = -entryA q u * frob q (entryA q u) := by
  simp only [entryB, map_sub, map_mul, map_div₀, frob_anti, frob_cast, map_ofNat,
    frob_frob]
  field_simp [two_ne_zero q hq]
  ring

def rawMatrix (u : H q) : Matrix (Fin 3) (Fin 3) (QuadraticField q) :=
  !![1, entryA q u, entryB q u; 0, 1, -frob q (entryA q u); 0, 0, 1]

theorem rawMatrix_one : rawMatrix q 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rawMatrix, entryA, entryB, -sigma_apply]

theorem rawMatrix_mul (hq : Admissible q) (u v : H q) :
    rawMatrix q (u * v) = rawMatrix q u * rawMatrix q v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rawMatrix, entryA_mul, entryB_mul q hq, Matrix.mul_apply, Fin.sum_univ_three,
      map_add, -sigma_apply] <;> ring

def matrixHom (hq : Admissible q) : H q →* Matrix (Fin 3) (Fin 3) (QuadraticField q) where
  toFun := rawMatrix q
  map_one' := rawMatrix_one q
  map_mul' := rawMatrix_mul q hq

def matrixUnit (hq : Admissible q) : H q →* (Matrix (Fin 3) (Fin 3) (QuadraticField q))ˣ :=
  MonoidHom.toHomUnits (matrixHom q hq)

theorem matrixUnit_val (hq : Admissible q) (u : H q) :
    (matrixUnit q hq u).val = rawMatrix q u := rfl

theorem rawMatrix_det (u : H q) : Matrix.det (rawMatrix q u) = 1 := by
  simp [rawMatrix, Matrix.det_fin_three]

def reversingGram : Matrix (Fin 3) (Fin 3) (QuadraticField q) :=
  !![0, 0, 1; 0, 1, 0; 1, 0, 0]

theorem rawMatrix_gram (hq : Admissible q) (u : H q) :
    ((rawMatrix q u).map (frob q)).transpose * reversingGram q * rawMatrix q u =
      reversingGram q := by
  have hb := entryB_hermitian q hq u
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rawMatrix, reversingGram, Matrix.mul_apply, Fin.sum_univ_three,
      frob_frob, -sigma_apply] <;> linear_combination hb

theorem entryA_zero_iff (hq : Admissible q) (u : H q) :
    entryA q u = 0 ↔ u.x = 0 ∧ u.y = 0 := by
  constructor
  · intro h
    have hs : castF q u.x - anti q / 2 * castF q u.y = 0 := by
      rw [← frob_entryA, h, map_zero]
    have hx : castF q u.x = 0 := by
      have hh : (2 : QuadraticField q) * castF q u.x = 0 := by
        change castF q u.x + anti q / 2 * castF q u.y = 0 at h
        linear_combination h + hs
      exact (mul_eq_zero.mp hh).resolve_left (two_ne_zero q hq)
    have hy : castF q u.y = 0 := by
      have hh : anti q / 2 * castF q u.y = 0 := by
        simpa [entryA, hx] using h
      exact (mul_eq_zero.mp hh).resolve_left (div_ne_zero (anti_ne_zero q) (two_ne_zero q hq))
    exact ⟨(algebraMap (ZMod q) (QuadraticField q)).injective (by simpa using hx),
      (algebraMap (ZMod q) (QuadraticField q)).injective (by simpa using hy)⟩
  · rintro ⟨hx, hy⟩
    simp [entryA, hx, hy]

theorem matrixUnit_injective (hq : Admissible q) : Function.Injective (matrixUnit q hq) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro u hu
  have he : rawMatrix q u = 1 := congrArg Units.val hu
  have ha : entryA q u = 0 := by
    simpa [rawMatrix] using congrArg (fun M : Matrix (Fin 3) (Fin 3) (QuadraticField q) => M 0 1) he
  obtain ⟨hx, hy⟩ := (entryA_zero_iff q hq u).mp ha
  have hb : entryB q u = 0 := by
    simpa [rawMatrix] using congrArg (fun M : Matrix (Fin 3) (Fin 3) (QuadraticField q) => M 0 2) he
  have hz : castF q u.z = 0 := by
    simp only [entryB, hx, hy, map_zero, zero_mul, zero_div, sub_zero, ha, mul_zero] at hb
    exact (mul_eq_zero.mp hb).resolve_left (anti_ne_zero q)
  exact Heis.ext hx hy ((algebraMap (ZMod q) (QuadraticField q)).injective (by simpa using hz))

end Feit.ConductorWidthUnitaryHeisenberg
