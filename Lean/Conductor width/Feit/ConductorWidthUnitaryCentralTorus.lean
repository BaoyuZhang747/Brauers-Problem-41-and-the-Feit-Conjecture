import Feit.ConductorWidthUnitaryRoot

/-! The literal image of the Heisenberg center and its normalization by
the explicit diagonal torus, proved by the original three-by-three matrices. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthUnitaryHeisenberg
open ConductorWidthUnitary QuadraticFiniteFieldTraceOneR2
variable (q : ℕ) [Fact q.Prime]

def centralRootImage (hq : Admissible q) : Subgroup (reversingSU3 q) :=
  (C q).map (reversingHeisenberg q hq)

theorem centralRootImage_commutes (hq : Admissible q)
    (a b : centralRootImage q hq) : a * b = b * a := by
  obtain ⟨u, hu, heu⟩ := a.property
  obtain ⟨v, hv, hev⟩ := b.property
  apply Subtype.ext
  change a.val * b.val = b.val * a.val
  rw [← heu, ← hev, ← map_mul, ← map_mul, central_commutes (⟨v, hv⟩ : C q) u]

theorem central_entryB_skew (hq : Admissible q) (c : C q) :
    frob q (entryB q c.val) = -entryB q c.val := by
  have ha := (entryA_zero_iff q hq c.val).mpr c.property
  have hb := entryB_hermitian q hq c.val
  rw [ha, neg_zero, zero_mul] at hb
  linear_combination hb

theorem centralRoot_matrix (hq : Admissible q) (c : C q) :
    (reversingHeisenberg q hq c.val).val.val =
      !![1, 0, entryB q c.val; 0, 1, 0; 0, 0, 1] := by
  have ha := (entryA_zero_iff q hq c.val).mpr c.property
  change rawMatrix q c.val = _
  simp only [rawMatrix, ha, map_zero, neg_zero]

theorem torus_conjugate_central_mem (hq : Admissible q)
    (s : (QuadraticField q)ˣ) (c : C q) :
    torusElement q s * reversingHeisenberg q hq c.val * (torusElement q s)⁻¹ ∈
      centralRootImage q hq := by
  let b : QuadraticField q := entryB q c.val / (frob q s.val * s.val)
  have hf : frob q s.val ≠ 0 := (map_ne_zero (frob q)).mpr s.ne_zero
  have hb : frob q b = -b := by
    dsimp [b]
    rw [map_div₀, map_mul, frob_frob, central_entryB_skew q hq]
    simp only [mul_comm, neg_div]
  have he : torusElement q s * reversingHeisenberg q hq c.val * (torusElement q s)⁻¹ =
      rootElement q hq b hb := by
    apply Subtype.ext
    apply Units.ext
    change (torusUnit q s).val * (reversingHeisenberg q hq c.val).val.val *
      (torusUnit q s).inv = (rootElement q hq b hb).val.val
    rw [centralRoot_matrix, rootElement_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [torusUnit, torusMatrix, Matrix.mul_apply, Fin.sum_univ_three,
        b, hf, s.ne_zero, -sigma_apply] <;> field_simp <;> ring
  rw [he]
  refine ⟨rootCoordinates q hq b hb, ?_, rfl⟩
  exact (entryA_zero_iff q hq _).mp (rootCoordinates_entries q hq b hb).1

end Feit.ConductorWidthUnitaryHeisenberg
