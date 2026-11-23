import Feit.ClassicalBlockMonomialActionR7
import Feit.TypeACyclicRestrictedEquivR10

/-! The actual determinant-one and SAME-weight restrictions needed by the
cyclic point equivalences. Preservation is derived from the literal matrix
and quotient actions; it is not supplied as a rational-model assumption. -/
noncomputable section
namespace Feit.TypeACyclicMatrixRestrictionsR10
open Matrix GeneralLinearWeightCentralizerR6 WeightCentralizerFrobeniusPowerR6
open ProjectiveMatrixFrobeniusR7
variable (I L : Type) [Fintype I] [DecidableEq I] [Field L]
  (weight : I→ℤ)

def primalCarrier (lower : Bool) : Subgroup (GeneralLinearGroup I L) :=
  GeneralLinearGroup.det.ker ⊓ if lower then centralizer I weight L else ⊤

def dualCarrier (lower : Bool) : Subgroup (ProjGenLinGroup I L) :=
  if lower then (centralizer I weight L).map ProjGenLinGroup.mk else ⊤

theorem primal_mem_iff (lower : Bool) (e : Equiv.Perm I)
    (he : ∀i j,weight (e i)=weight (e j)↔weight i=weight j)
    (b : Bool) (c : L≃+*L) (g : GeneralLinearGroup I L) :
    ambient I L e b c g∈primalCarrier I L weight lower↔g∈primalCarrier I L weight lower := by
  change (_∧_)↔(_∧_)
  apply and_congr (ClassicalBlockMonomialActionR7.ambient_det_one_iff I L e b c g)
  cases lower
  · exact Iff.rfl
  · exact ambient_mem I L weight e he b c g

theorem automorphismHom_symm_mk (a : MulAut (GeneralLinearGroup I L))
    (g : GeneralLinearGroup I L) :
    (automorphismHom I L a).symm (ProjGenLinGroup.mk g)=ProjGenLinGroup.mk (a.symm g) := by
  change (automorphismHom I L a)⁻¹ (ProjGenLinGroup.mk g)=_
  rw [←map_inv]
  exact automorphismHom_mk I L a.symm g

theorem dual_mem (lower : Bool) (e : Equiv.Perm I)
    (he : ∀i j,weight (e i)=weight (e j)↔weight i=weight j)
    (b : Bool) (c : L≃+*L) (g : ProjGenLinGroup I L)
    (hg : g∈dualCarrier I L weight lower) :
    action I L e b c g∈dualCarrier I L weight lower := by
  cases lower
  · trivial
  · obtain ⟨x,hx,rfl⟩ := hg
    exact ⟨ambient I L e b c x,(ambient_mem I L weight e he b c x).mpr hx,
      (action_mk I L e b c x).symm⟩

theorem dual_inverse_mem (lower : Bool) (e : Equiv.Perm I)
    (he : ∀i j,weight (e i)=weight (e j)↔weight i=weight j)
    (b : Bool) (c : L≃+*L) (g : ProjGenLinGroup I L)
    (hg : g∈dualCarrier I L weight lower) :
    (action I L e b c).symm g∈dualCarrier I L weight lower := by
  cases lower
  · trivial
  · obtain ⟨x,hx,rfl⟩ := hg
    refine ⟨(ambient I L e b c).symm x,?_,?_⟩
    · change x∈centralizer I weight L at hx
      apply (ambient_mem I L weight e he b c _).mp
      rw [MulEquiv.apply_symm_apply]
      exact hx
    · exact (automorphismHom_symm_mk I L (ambient I L e b c) x).symm

/-- A Levi frame need not have determinant one to preserve this restriction. -/
theorem frame_primal_mem_iff (lower : Bool) (H g : GeneralLinearGroup I L)
    (hH : H∈centralizer I weight L) :
    H*g*H⁻¹∈primalCarrier I L weight lower↔g∈primalCarrier I L weight lower := by
  have hd : GeneralLinearGroup.det (H*g*H⁻¹)=GeneralLinearGroup.det g := by
    simp [map_mul,map_inv,mul_comm,mul_left_comm,mul_assoc]
  change (_∧_)↔(_∧_)
  apply and_congr (by change GeneralLinearGroup.det (H*g*H⁻¹)=1↔GeneralLinearGroup.det g=1; rw [hd])
  cases lower
  · exact Iff.rfl
  · constructor
    · intro h
      have ht := (centralizer I weight L).mul_mem
        ((centralizer I weight L).mul_mem ((centralizer I weight L).inv_mem hH) h) hH
      have he : H⁻¹*(H*g*H⁻¹)*H=g := by group
      rwa [he] at ht
    · intro h
      exact (centralizer I weight L).mul_mem
        ((centralizer I weight L).mul_mem hH h) ((centralizer I weight L).inv_mem hH)

end Feit.TypeACyclicMatrixRestrictionsR10
