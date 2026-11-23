import Feit.ClassicalBlockRationalDLInterfaceR7
import Feit.ProjectiveMatrixFrobeniusR7
import Feit.WeightCentralizerActionPowersR7

/-! Literal conjugated-torus membership is transported by the actual field
semilinear automorphism and its whole-center projective quotient. No torus
matching premise or inverse coefficient-algebra Frobenius is supplied. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeATorusFieldMembershipR10
open Matrix ClassicalBlockRationalDLInterfaceR7
open WeightCentralizerFrobeniusPowerR6 WeightCentralizerActionPowersR7
variable (L : Type) [Field L] (n : ℕ)

/-- The existing equality-weight guard specializes to the literal diagonal torus. -/
theorem ambient_diagonal_mem (e : Equiv.Perm (Fin n)) (b : Bool) (f : L≃+*L)
    (g : GeneralLinearGroup (Fin n) L) :
    ambient (Fin n) L e b f g∈diagonalTorus L n ↔ g∈diagonalTorus L n := by
  have hw : Function.Injective (fun i : Fin n => (i.val:ℤ)) := by
    intro i j h
    apply Fin.ext
    change (i.val:ℤ)=(j.val:ℤ) at h
    exact_mod_cast h
  have he : ∀i j : Fin n, ((e i).val:ℤ)=(e j).val ↔ (i.val:ℤ)=j.val := by
    intro i j
    rw [hw.eq_iff,hw.eq_iff]
    exact e.injective.eq_iff
  exact ambient_mem (Fin n) L (fun i=>(i.val:ℤ)) e he b f g

/-- Conjugation coordinates commute with any automorphism preserving this torus. -/
theorem automorphism_torus_mem (a : MulAut (GeneralLinearGroup (Fin n) L))
    (ha : ∀g, a g∈diagonalTorus L n ↔ g∈diagonalTorus L n)
    (C g : GeneralLinearGroup (Fin n) L) :
    a g∈torusConjugate L n (a C) ↔ g∈torusConjugate L n C := by
  unfold torusConjugate
  rw [Subgroup.mem_map_equiv,Subgroup.mem_map_equiv]
  simpa only [MulAut.conj_symm_apply,map_mul,map_inv] using ha (C⁻¹*g*C)

/-- The projective statement uses the existing whole-center quotient automorphism. -/
theorem automorphism_projective_torus_mem
    (a : MulAut (GeneralLinearGroup (Fin n) L))
    (ha : ∀g, a g∈diagonalTorus L n ↔ g∈diagonalTorus L n)
    (C : GeneralLinearGroup (Fin n) L) (x : ProjGenLinGroup (Fin n) L) :
    ProjectiveMatrixFrobeniusR7.automorphismHom (Fin n) L a x∈
        (torusConjugate L n (a C)).map ProjGenLinGroup.mk ↔
      x∈(torusConjugate L n C).map ProjGenLinGroup.mk := by
  constructor
  · rintro ⟨g,hg,hx⟩
    refine ⟨a.symm g,?_,?_⟩
    · apply (automorphism_torus_mem L n a ha C (a.symm g)).mp
      change g ∈ torusConjugate L n (a C) at hg
      simpa only [MulEquiv.apply_symm_apply] using hg
    · apply (ProjectiveMatrixFrobeniusR7.automorphismHom (Fin n) L a).injective
      rw [ProjectiveMatrixFrobeniusR7.automorphismHom_mk,MulEquiv.apply_symm_apply]
      exact hx
  · rintro ⟨g,hg,rfl⟩
    refine ⟨a g,(automorphism_torus_mem L n a ha C g).mpr hg,?_⟩
    exact (ProjectiveMatrixFrobeniusR7.automorphismHom_mk (Fin n) L a g).symm

variable (e : Equiv.Perm (Fin n)) (b : Bool) (f : L≃+*L)

theorem ambient_torus_mem (C g : GeneralLinearGroup (Fin n) L) :
    ambient (Fin n) L e b f g∈torusConjugate L n (ambient (Fin n) L e b f C) ↔
      g∈torusConjugate L n C :=
  automorphism_torus_mem L n (ambient (Fin n) L e b f)
    (ambient_diagonal_mem L n e b f) C g

theorem projective_torus_mem (C : GeneralLinearGroup (Fin n) L)
    (x : ProjGenLinGroup (Fin n) L) :
    ProjectiveMatrixFrobeniusR7.action (Fin n) L e b f x∈
        (torusConjugate L n (ambient (Fin n) L e b f C)).map ProjGenLinGroup.mk ↔
      x∈(torusConjugate L n C).map ProjGenLinGroup.mk :=
  automorphism_projective_torus_mem L n (ambient (Fin n) L e b f)
    (ambient_diagonal_mem L n e b f) C x

theorem ambient_power_torus_mem (m : ℕ) (C g : GeneralLinearGroup (Fin n) L) :
    ((ambient (Fin n) L e b f)^m) g∈
        torusConjugate L n (((ambient (Fin n) L e b f)^m) C) ↔
      g∈torusConjugate L n C := by
  rw [ambient_power]
  exact ambient_torus_mem L n (e^m) (powerGraph b m) (f^m) C g

theorem inverse_power_torus_mem (m : ℕ) (C g : GeneralLinearGroup (Fin n) L) :
    ((ambient (Fin n) L e b f)^m).symm g∈
        torusConjugate L n (((ambient (Fin n) L e b f)^m).symm C) ↔
      g∈torusConjugate L n C := by
  simpa only [MulEquiv.apply_symm_apply] using
    (ambient_power_torus_mem L n e b f m
      (((ambient (Fin n) L e b f)^m).symm C)
      (((ambient (Fin n) L e b f)^m).symm g)).symm

theorem projective_power_torus_mem (m : ℕ) (C : GeneralLinearGroup (Fin n) L)
    (x : ProjGenLinGroup (Fin n) L) :
    ((ProjectiveMatrixFrobeniusR7.action (Fin n) L e b f)^m) x∈
        (torusConjugate L n (((ambient (Fin n) L e b f)^m) C)).map ProjGenLinGroup.mk ↔
      x∈(torusConjugate L n C).map ProjGenLinGroup.mk := by
  change ((ProjectiveMatrixFrobeniusR7.automorphismHom (Fin n) L
    (ambient (Fin n) L e b f))^m) x∈_ ↔ _
  rw [←map_pow,ambient_power]
  exact projective_torus_mem L n (e^m) (powerGraph b m) (f^m) C x

theorem projective_inverse_power_torus_mem (m : ℕ)
    (C : GeneralLinearGroup (Fin n) L) (x : ProjGenLinGroup (Fin n) L) :
    ((ProjectiveMatrixFrobeniusR7.action (Fin n) L e b f)^m).symm x∈
        (torusConjugate L n (((ambient (Fin n) L e b f)^m).symm C)).map ProjGenLinGroup.mk ↔
      x∈(torusConjugate L n C).map ProjGenLinGroup.mk := by
  simpa only [MulEquiv.apply_symm_apply] using
    (projective_power_torus_mem L n e b f m
      (((ambient (Fin n) L e b f)^m).symm C)
      (((ProjectiveMatrixFrobeniusR7.action (Fin n) L e b f)^m).symm x)).symm

end Feit.TypeATorusFieldMembershipR10
