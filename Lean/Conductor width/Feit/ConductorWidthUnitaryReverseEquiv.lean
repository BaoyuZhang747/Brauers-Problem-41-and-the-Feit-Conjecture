import Feit.ConductorWidthUnitaryReverse

/-! The reversing-Gram determinant-one group and the original identity-Gram
SU3 are the same concrete matrix group up to the constructed form isometry.
The literal Heisenberg inclusions agree under this isomorphism. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthUnitaryHeisenberg
open ConductorWidthUnitary CenteredStandardSpecialUnitaryR3
open FiniteUnitaryFixedMatricesR3 HermitianIsometryGroupEquivR3

variable (q : ℕ) [Fact q.Prime]

def reversingUnitaryEquiv :
    unitaryGroup (frob q).toRingEquiv (gramUnit q) ≃* GU3 q :=
  (groupEquiv (frob q).toRingEquiv (gramUnit q) 1 (formUnit q)
    (formUnit_gram q)).symm

theorem reversingUnitaryEquiv_det
    (u : unitaryGroup (frob q).toRingEquiv (gramUnit q)) :
    Matrix.det (reversingUnitaryEquiv q u).val.val = Matrix.det u.val.val := by
  change Matrix.det (((formUnit q)⁻¹).val * u.val.val * (formUnit q).val) = _
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    Units.inv_mul, Matrix.det_one, one_mul]

private theorem mem_reversingSU3_unitary_det
    (u : (Matrix (Fin 3) (Fin 3) (QuadraticField q))ˣ) :
    u ∈ reversingSU3 q ↔
      u ∈ unitaryGroup (frob q).toRingEquiv (gramUnit q) ∧ Matrix.det u.val = 1 := by
  simp only [reversingSU3, Subgroup.mem_inf, MonoidHom.mem_ker,
    Units.ext_iff, Units.coe_map, Matrix.coe_detMonoidHom, Units.val_one]

def reversingToGU : reversingSU3 q →*
    unitaryGroup (frob q).toRingEquiv (gramUnit q) where
  toFun u := ⟨u.val, u.property.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Actual change of Hermitian form, restricted to determinant one. -/
def reversingEquiv : reversingSU3 q ≃* SU3 q where
  toFun u := ⟨(reversingUnitaryEquiv q (reversingToGU q u)).val,
    (mem_standardSU (ZMod q) (QuadraticField q) (quadratic_degree q) 3 _).mpr
      ⟨(reversingUnitaryEquiv q (reversingToGU q u)).property, by
        rw [reversingUnitaryEquiv_det]
        exact ((mem_reversingSU3_unitary_det q u.val).mp u.property).2⟩⟩
  invFun v := ⟨((reversingUnitaryEquiv q).symm (specialInclusion q v)).val,
    (mem_reversingSU3_unitary_det q _).mpr
      ⟨((reversingUnitaryEquiv q).symm (specialInclusion q v)).property, by
        rw [← reversingUnitaryEquiv_det q, MulEquiv.apply_symm_apply]
        exact ((mem_standardSU (ZMod q) (QuadraticField q) (quadratic_degree q) 3
          v.val).mp v.property).2⟩⟩
  left_inv u := by
    apply Subtype.ext
    exact congrArg (fun x : unitaryGroup (frob q).toRingEquiv (gramUnit q) => x.val)
      ((reversingUnitaryEquiv q).symm_apply_apply (reversingToGU q u))
  right_inv v := by
    apply Subtype.ext
    exact congrArg (fun x : GU3 q => x.val)
      ((reversingUnitaryEquiv q).apply_symm_apply (specialInclusion q v))
  map_mul' u v := by
    apply Subtype.ext
    exact congrArg (fun x : GU3 q => x.val)
      ((reversingUnitaryEquiv q).map_mul (reversingToGU q u) (reversingToGU q v))

theorem reversingEquiv_val (u : reversingSU3 q) :
    (reversingEquiv q u).val = (formUnit q)⁻¹ * u.val * formUnit q := rfl

@[simp] theorem reversingEquiv_heisenberg (hq : Admissible q) (u : H q) :
    reversingEquiv q (reversingHeisenberg q hq u) = inclusion q hq u := rfl

theorem reversingHeisenberg_comp (hq : Admissible q) :
    (reversingEquiv q).toMonoidHom.comp (reversingHeisenberg q hq) =
      inclusion q hq := rfl

theorem reversingHeisenberg_range_map (hq : Admissible q) :
    (reversingHeisenberg q hq).range.map (reversingEquiv q).toMonoidHom = image q hq := by
  rw [← MonoidHom.range_comp, reversingHeisenberg_comp]

theorem card_reversingSU3 : Nat.card (reversingSU3 q) = Nat.card (SU3 q) :=
  Nat.card_congr (reversingEquiv q).toEquiv

theorem reversingHeisenberg_index (hq : Admissible q) :
    (reversingHeisenberg q hq).range.index = (image q hq).index := by
  rw [← reversingHeisenberg_range_map]
  exact (Subgroup.index_map_equiv _ (reversingEquiv q)).symm

end Feit.ConductorWidthUnitaryHeisenberg
