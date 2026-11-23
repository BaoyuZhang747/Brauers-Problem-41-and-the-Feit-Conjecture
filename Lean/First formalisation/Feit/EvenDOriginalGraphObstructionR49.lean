import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group
import Mathlib.Tactic.Push

/-! The original D1(iii) conjugation contradiction with the literal Dickson
kernel. The no-one-eigenvalue centralizer factorization is explicitly the
still-separate D1(ii) input; each general-linear block has trivial Dickson
image. The proof constructs the SAME corrected centralizing isometry and
forces an eigenvalue-one block. This does not reconstruct quadratic-space
spectral theory or claim the original block decomposition has been checked.
-/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalGraphObstructionR49

theorem original_graph_fixed_class_has_one_eigenvalue
    {O D E Y J : Type*} [Group O] [Group D] [One E]
    (dickson : O →* D) (s j : O) (hj : dickson j≠1)
    (eigenvalue : Y → E) (block : J → Subgroup O)
    (hblock : ∀ b : J, block b≤dickson.ker)
    (hcentralizer : (∀ y : Y, eigenvalue y≠1) →
      Subgroup.centralizer ({s} : Set O)≤⨆ b : J, block b)
    (hclass : ∃ g : dickson.ker, j*s*j⁻¹=(g : O)*s*(g : O)⁻¹) :
    ∃ y : Y, eigenvalue y=1 := by
  classical
  by_contra hnone
  push_neg at hnone
  obtain ⟨g,hg⟩ := hclass
  let c : O := (g : O)⁻¹*j
  have hc : c*s*c⁻¹=s := by
    calc
      _=(g : O)⁻¹*(j*s*j⁻¹)*(g : O) := by dsimp [c];group
      _=s := by rw [hg];group
  have hcmem : c∈Subgroup.centralizer ({s} : Set O) :=
    Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hc)
  have hker : c∈dickson.ker := (iSup_le hblock) (hcentralizer hnone hcmem)
  have hc1 : dickson c=1 := hker
  have hg1 : dickson (g : O)=1 := g.property
  apply hj
  simpa only [c,map_mul,map_inv,hg1,inv_one,one_mul] using hc1

#check original_graph_fixed_class_has_one_eigenvalue
end Feit.EvenDOriginalGraphObstructionR49
