import Feit.RegularSemilinearExtensionR8
import Feit.ProjectiveMatrixFrobeniusR7
import Feit.FiniteFieldFixedMatricesR3

/-! Literal actions of a regular semidirect extension on the regular group,
its ambient matrices and their actual PGL quotient. Fixed-point closure and
faithful coefficient reflection are proved without a source comparison input. -/
noncomputable section
namespace Feit.RegularMatrixExtensionActionR8
open Matrix
variable {G Q : Type*} [Group G] [Group Q]

def regularGAction (A : Q→*MulAut G) : SemidirectProduct G Q A→*MulAut G :=
  RegularSemilinearExtensionR8.action (MonoidHom.id G) (MulAut.conj : G→*MulAut G)
    A A (fun _ _ h=>h) (fun _ _=>rfl) (fun _ _=>rfl)

theorem regularGAction_element (A : Q→*MulAut G) (x : SemidirectProduct G Q A) (g : G) :
    regularGAction A x g=x.left*A x.right g*x.left⁻¹ := rfl

theorem regularGAction_regular (A : Q→*MulAut G) (g : G) :
    regularGAction A (SemidirectProduct.inl g)=MulAut.conj g := by
  apply MulEquiv.ext
  intro y
  change g*A 1 y*g⁻¹=g*y*g⁻¹
  rw [map_one,MulAut.one_apply]

variable (I K : Type*) [Fintype I] [DecidableEq I] [Field K]
  (j : G→*GeneralLinearGroup I K) (A : Q→*MulAut G)
  (B : Q→*MulAut (GeneralLinearGroup I K))
  (hAB : ∀q g,j (A q g)=B q (j g))

include hAB in
theorem equivariance (q : Q) (g : G) :
    MulAut.conj (j (A q g))=B q*MulAut.conj (j g)*(B q)⁻¹ := by
  apply MulEquiv.ext
  intro y
  change j (A q g)*y*(j (A q g))⁻¹=B q (j g*(B q).symm y*(j g)⁻¹)
  rw [hAB,map_mul,map_mul,map_inv,MulEquiv.apply_symm_apply]

def matrixAction : SemidirectProduct G Q A→*MulAut (GeneralLinearGroup I K) :=
  SemidirectProduct.lift ((MulAut.conj : GeneralLinearGroup I K→*MulAut _).comp j) B
    (fun q=>by
      apply MonoidHom.ext
      intro g
      exact equivariance I K j A B hAB q g)

theorem matrix_element (x : SemidirectProduct G Q A) (g : GeneralLinearGroup I K) :
    matrixAction I K j A B hAB x g=j x.left*B x.right g*(j x.left)⁻¹ := rfl

theorem inclusion_square (x : SemidirectProduct G Q A) (g : G) :
    matrixAction I K j A B hAB x (j g)=j (regularGAction A x g) := by
  rw [matrix_element,regularGAction_element,map_mul,map_mul,map_inv,hAB]

def projectiveAction : SemidirectProduct G Q A→*MulAut (ProjGenLinGroup I K) :=
  (ProjectiveMatrixFrobeniusR7.automorphismHom I K).comp (matrixAction I K j A B hAB)

theorem projective_mk (x : SemidirectProduct G Q A) (g : GeneralLinearGroup I K) :
    projectiveAction I K j A B hAB x (ProjGenLinGroup.mk g)=
      ProjGenLinGroup.mk (matrixAction I K j A B hAB x g) :=
  ProjectiveMatrixFrobeniusR7.automorphismHom_mk I K _ g

theorem projective_inclusion (x : SemidirectProduct G Q A) (g : G) :
    projectiveAction I K j A B hAB x (ProjGenLinGroup.mk (j g))=
      ProjGenLinGroup.mk (j (regularGAction A x g)) := by
  rw [projective_mk,inclusion_square]

theorem projective_regular (g : G) (s : ProjGenLinGroup I K) :
    projectiveAction I K j A B hAB (SemidirectProduct.inl g) s=
      ProjGenLinGroup.mk (j g)*s*(ProjGenLinGroup.mk (j g))⁻¹ := by
  obtain ⟨t,rfl⟩ := ProjGenLinGroup.mk_surjective s
  rw [projective_mk,matrix_element]
  change ProjGenLinGroup.mk (j g*B 1 t*(j g)⁻¹)=_
  rw [map_one,MulAut.one_apply,map_mul,map_mul,map_inv]

section Fixed
variable {X H : Type*} [Group X] [Group H]

def fixedPoint (rho : X→*MulAut H) (s : H) : Subgroup X where
  carrier := {x | rho x s=s}
  one_mem' := by simp only [Set.mem_setOf_eq,map_one,MulAut.one_apply]
  mul_mem' hx hy := by
    change rho (_*_) s=s
    rw [map_mul]
    change rho _ (rho _ s)=s
    rw [hy,hx]
  inv_mem' {x} hx := by
    change rho x⁻¹ s=s
    rw [map_inv]
    change (rho x).symm s=s
    exact (congrArg (rho x).symm hx).symm.trans ((rho x).symm_apply_apply s)

theorem closure_pair_fixed (rho : X→*MulAut H) (s : H) (x y : X)
    (hx : rho x s=s) (hy : rho y s=s) :
    ∀z∈Subgroup.closure ({x,y}:Set X),rho z s=s := by
  have hle : Subgroup.closure ({x,y}:Set X)≤fixedPoint rho s := by
    apply (Subgroup.closure_le _).mpr
    intro z hz
    rcases hz with rfl|rfl
    · exact hx
    · exact hy
  exact fun z hz=>hle hz
end Fixed

section Reflect
variable (L : Type*) [Field L]

theorem projective_reflect (i : GeneralLinearGroup I K→*GeneralLinearGroup I L)
    (hi : Function.Injective i) (g h : GeneralLinearGroup I K)
    (he : ProjGenLinGroup.mk (i g)=ProjGenLinGroup.mk (i h)) :
    ProjGenLinGroup.mk g=ProjGenLinGroup.mk h := by
  have hc : i (g*h⁻¹)∈Subgroup.center (GeneralLinearGroup I L) := by
    rw [←ProjGenLinGroup.ker_mk]
    change ProjGenLinGroup.mk (i (g*h⁻¹))=1
    rw [map_mul,map_inv,map_mul,map_inv,he,mul_inv_cancel]
  have hd : g*h⁻¹∈Subgroup.center (GeneralLinearGroup I K) := by
    rw [Subgroup.mem_center_iff]
    intro a
    apply hi
    simpa only [map_mul] using (Subgroup.mem_center_iff.mp hc) (i a)
  have hk : ProjGenLinGroup.mk (g*h⁻¹)=1 := by
    change g*h⁻¹∈(ProjGenLinGroup.mk : GeneralLinearGroup I K→*ProjGenLinGroup I K).ker
    rw [ProjGenLinGroup.ker_mk]
    exact hd
  simpa only [map_mul,map_inv,mul_inv_eq_one] using hk
end Reflect
end Feit.RegularMatrixExtensionActionR8
