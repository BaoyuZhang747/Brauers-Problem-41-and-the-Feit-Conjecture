import Feit.TypeATorusFieldMembershipR10
import Feit.TypeACyclicFixedEquivR10

/-! Actual fixed-coordinate membership for the forward and opposite torus
families. The coordinate formulas are derived from the literal cyclic point
automorphisms. No torus matching or fixed-coordinate premise is supplied. -/
noncomputable section
namespace Feit.TypeAOldTorusFixedMembershipR10
open Matrix LangFixedTransporterR3 ClassicalBlockRationalDLInterfaceR7
open WeightCentralizerFrobeniusPowerR6 TypeACyclicFixedEquivR10
variable (L : Type) [Field L] (n r : ℕ)
  (e : Equiv.Perm (Fin n)) (b : Bool) (f : L≃+*L)

theorem frame_torus_mem (H C g : GeneralLinearGroup (Fin n) L) :
    g∈torusConjugate L n (H*C) ↔ H⁻¹*g*H∈torusConjugate L n C := by
  unfold torusConjugate
  rw [Subgroup.mem_map_equiv,Subgroup.mem_map_equiv]
  simp only [MulAut.conj_symm_apply,_root_.mul_inv_rev,mul_assoc]

theorem right_coordinate_torus_mem
    (wrap : MulAut (GeneralLinearGroup (Fin n) L))
    (C : GeneralLinearGroup (Fin n) L)
    (x : fixedSubgroup (rightAut (GeneralLinearGroup (Fin n) L) r
      (ambient (Fin n) L e b f) wrap)) (i : Fin (r+1)) :
    x.val i∈torusConjugate L n (((ambient (Fin n) L e b f)^i.val) C) ↔
      x.val 0∈torusConjugate L n C := by
  rw [right_fixed_coordinates]
  exact TypeATorusFieldMembershipR10.ambient_power_torus_mem L n e b f i.val C (x.val 0)

theorem right_all_torus_mem
    (wrap : MulAut (GeneralLinearGroup (Fin n) L))
    (C : GeneralLinearGroup (Fin n) L)
    (x : fixedSubgroup (rightAut (GeneralLinearGroup (Fin n) L) r
      (ambient (Fin n) L e b f) wrap)) :
    (∀i : Fin (r+1),x.val i∈torusConjugate L n
      (((ambient (Fin n) L e b f)^i.val) C)) ↔ x.val 0∈torusConjugate L n C := by
  constructor
  · intro h
    exact (right_coordinate_torus_mem L n r e b f wrap C x 0).mp (h 0)
  · intro h i
    exact (right_coordinate_torus_mem L n r e b f wrap C x i).mpr h

theorem left_coordinate_torus_mem
    (wrap : MulAut (ProjGenLinGroup (Fin n) L))
    (C : GeneralLinearGroup (Fin n) L)
    (x : fixedSubgroup (leftAut (ProjGenLinGroup (Fin n) L) r
      (ProjectiveMatrixFrobeniusR7.action (Fin n) L e b f) wrap)) (i : Fin (r+1)) :
    x.val i∈(torusConjugate L n
      (((ambient (Fin n) L e b f)^i.val).symm C)).map ProjGenLinGroup.mk ↔
      x.val 0∈(torusConjugate L n C).map ProjGenLinGroup.mk := by
  rw [left_fixed_coordinates]
  have hi : (ProjectiveMatrixFrobeniusR7.action (Fin n) L e b f).symm^i.val=
      ((ProjectiveMatrixFrobeniusR7.action (Fin n) L e b f)^i.val).symm :=
    inv_pow _ _
  change ((ProjectiveMatrixFrobeniusR7.action (Fin n) L e b f).symm^i.val) (x.val 0)∈_ ↔ _
  rw [hi]
  exact TypeATorusFieldMembershipR10.projective_inverse_power_torus_mem L n e b f i.val C (x.val 0)

theorem left_all_torus_mem
    (wrap : MulAut (ProjGenLinGroup (Fin n) L))
    (C : GeneralLinearGroup (Fin n) L)
    (x : fixedSubgroup (leftAut (ProjGenLinGroup (Fin n) L) r
      (ProjectiveMatrixFrobeniusR7.action (Fin n) L e b f) wrap)) :
    (∀i : Fin (r+1),x.val i∈(torusConjugate L n
      (((ambient (Fin n) L e b f)^i.val).symm C)).map ProjGenLinGroup.mk) ↔
      x.val 0∈(torusConjugate L n C).map ProjGenLinGroup.mk := by
  constructor
  · intro h
    exact (left_coordinate_torus_mem L n r e b f wrap C x 0).mp (h 0)
  · intro h i
    exact (left_coordinate_torus_mem L n r e b f wrap C x i).mpr h

end Feit.TypeAOldTorusFixedMembershipR10
