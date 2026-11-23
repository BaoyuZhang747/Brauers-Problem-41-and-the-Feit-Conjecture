import Feit.ConductorWidthUnitaryIsotropic

/-! The actual determinant-one reversing-Gram group acts on its nonzero
isotropic vectors. This is a concrete matrix group, with no order input. -/
noncomputable section
open scoped Classical
namespace Feit.ConductorWidthUnitaryHeisenberg
open ConductorWidthUnitary FiniteUnitaryFixedMatricesR3

variable (q : ℕ) [Fact q.Prime]

def reversingSU3 : Subgroup (Matrix (Fin 3) (Fin 3) (QuadraticField q))ˣ :=
  unitaryGroup (frob q).toRingEquiv (gramUnit q) ⊓
    (Units.map (Matrix.detMonoidHom : Matrix (Fin 3) (Fin 3) (QuadraticField q) →*
      QuadraticField q)).ker

theorem mem_reversingSU3 (u : (Matrix (Fin 3) (Fin 3) (QuadraticField q))ˣ) :
    u ∈ reversingSU3 q ↔
      (u.val.map (frob q)).transpose * reversingGram q * u.val = reversingGram q ∧
      Matrix.det u.val = 1 := by
  simp only [reversingSU3, Subgroup.mem_inf, mem_unitaryGroup, MonoidHom.mem_ker,
    Units.ext_iff, Units.coe_map, Matrix.coe_detMonoidHom, Units.val_one]
  rfl

def reversingHeisenberg (hq : Admissible q) : H q →* reversingSU3 q where
  toFun u := ⟨matrixUnit q hq u, (mem_reversingSU3 q _).mpr
    ⟨rawMatrix_gram q hq u, rawMatrix_det q u⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' u v := Subtype.ext (map_mul _ _ _)

theorem reversingHeisenberg_injective (hq : Admissible q) :
    Function.Injective (reversingHeisenberg q hq) := by
  intro u v h
  exact matrixUnit_injective q hq (congrArg Subtype.val h)

theorem hermitianValue_mulVec (u : reversingSU3 q) (v : Fin 3 → QuadraticField q) :
    hermitianValue q (u.val.val.mulVec v) = hermitianValue q v := by
  have hg := ((mem_reversingSU3 q u.val).mp u.property).1
  have hc (i j : Fin 3) :
      frob q (u.val.val 0 i) * u.val.val 2 j +
      frob q (u.val.val 1 i) * u.val.val 1 j +
      frob q (u.val.val 2 i) * u.val.val 0 j = reversingGram q i j := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, reversingGram, add_comm, add_left_comm, add_assoc,
      -QuadraticFiniteFieldTraceOneR2.sigma_apply]
      using congrArg (fun M : Matrix (Fin 3) (Fin 3) (QuadraticField q) => M i j) hg
  have h00 := hc 0 0; have h01 := hc 0 1; have h02 := hc 0 2
  have h10 := hc 1 0; have h11 := hc 1 1; have h12 := hc 1 2
  have h20 := hc 2 0; have h21 := hc 2 1; have h22 := hc 2 2
  simp only [reversingGram, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  simp only [hermitianValue, Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_add, map_mul]
  linear_combination
    (frob q (v 0) * v 0) * h00 +
    (frob q (v 0) * v 1) * h01 +
    (frob q (v 0) * v 2) * h02 +
    (frob q (v 1) * v 0) * h10 +
    (frob q (v 1) * v 1) * h11 +
    (frob q (v 1) * v 2) * h12 +
    (frob q (v 2) * v 0) * h20 +
    (frob q (v 2) * v 1) * h21 +
    (frob q (v 2) * v 2) * h22

instance reversingAction : MulAction (reversingSU3 q) (IsotropicVector q) where
  smul u v := ⟨u.val.val.mulVec v.val, by
    constructor
    · intro hz
      apply v.property.1
      have h := congrArg (fun w => u.val.inv.mulVec w) hz
      simpa only [Matrix.mulVec_mulVec, u.val.inv_val, Matrix.one_mulVec,
        Matrix.mulVec_zero] using h
    · rw [hermitianValue_mulVec]
      exact v.property.2⟩
  one_smul v := by
    apply Subtype.ext
    change (1 : Matrix (Fin 3) (Fin 3) (QuadraticField q)).mulVec v.val = v.val
    exact Matrix.one_mulVec _
  mul_smul u v w := by
    apply Subtype.ext
    change (u.val.val * v.val.val).mulVec w.val =
      u.val.val.mulVec (v.val.val.mulVec w.val)
    exact (Matrix.mulVec_mulVec _ _ _).symm

theorem reversing_smul_val (u : reversingSU3 q) (v : IsotropicVector q) :
    (u • v).val = u.val.val.mulVec v.val := rfl

end Feit.ConductorWidthUnitaryHeisenberg
