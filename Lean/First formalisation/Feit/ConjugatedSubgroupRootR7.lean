import Feit.SemidirectFrobeniusRootR7

/-! Exact LEFT norm conjugacy transports the actual subgroup to one preserved
by the ORIGINAL root. The full semidirect equality supplies the actual
coboundary, so no equality modulo the center or rational left factor is used. -/
noncomputable section
namespace Feit.ConjugatedSubgroupRootR7
open SemidirectFrobeniusRootR7
variable {G : Type*} [Group G]

theorem inner_mem_iff (M : Subgroup G) (l : G) (hl : l∈M) (g : G) :
    l*g*l⁻¹∈M ↔ g∈M := by
  constructor
  · intro h
    have hh := M.mul_mem (M.mul_mem (M.inv_mem hl) h) hl
    have he : l⁻¹*(l*g*l⁻¹)*l=g := by group
    rwa [he] at hh
  · intro h
    exact M.mul_mem (M.mul_mem hl h) (M.inv_mem hl)

theorem left_corrected_mem (M : Subgroup G) (f : MulAut G) (y l : G) (hl : l∈M)
    (hpres : ∀g,(MulAut.conj y*f) g∈M ↔g∈M) (g : G) :
    (MulAut.conj (l*y)*f) g∈M ↔g∈M := by
  have he : (MulAut.conj (l*y)*f) g=l*((MulAut.conj y*f) g)*l⁻¹ := by
    change (l*y)*f g*(l*y)⁻¹=l*(y*f g*y⁻¹)*l⁻¹
    group
  rw [he,inner_mem_iff M l hl]
  exact hpres g

theorem root_preserves_conjugate (M : Subgroup G) (f : MulAut G) (y l v : G) (hl : l∈M)
    (hpres : ∀g,(MulAut.conj y*f) g∈M ↔g∈M) (hv : v*(f v)⁻¹=l*y) (g : G) :
    f g∈M.comap (MulAut.conj v).toMonoidHom ↔g∈M.comap (MulAut.conj v).toMonoidHom := by
  change v*f g*v⁻¹∈M ↔v*g*v⁻¹∈M
  have he : v*f g*v⁻¹=(MulAut.conj (l*y)*f) (v*g*v⁻¹) := by
    change v*f g*v⁻¹=(l*y)*f (v*g*v⁻¹)*(l*y)⁻¹
    rw [←hv,map_mul,map_mul,map_inv]
    group
  rw [he]
  exact left_corrected_mem M f y l hl hpres _

theorem root_preserves_of_semidirect (M : Subgroup G) (f : MulAut G) (y l v : G) (hl : l∈M)
    (hpres : ∀g,(MulAut.conj y*f) g∈M ↔g∈M)
    (hv : element G v 1*element G 1 f*(element G v 1)⁻¹=element G (l*y) f) (g : G) :
    f g∈M.comap (MulAut.conj v).toMonoidHom ↔g∈M.comap (MulAut.conj v).toMonoidHom := by
  rw [conjugate_element] at hv
  exact root_preserves_conjugate M f y l v hl hpres (congrArg SemidirectProduct.left hv) g

variable {N : Type*} [Group N]

theorem original_conjugate (M : Subgroup G) (j : N→*G) (v : N) :
    (M.comap (MulAut.conj (j v)).toMonoidHom).comap j=
      (M.comap j).comap (MulAut.conj v).toMonoidHom := by
  ext g
  change j v*j g*(j v)⁻¹∈M ↔j (v*g*v⁻¹)∈M
  rw [map_mul,map_mul,map_inv]

theorem original_root_preserves (M : Subgroup G) (j : N→*G) (f : MulAut G) (a : MulAut N)
    (hword : ∀g,j (a g)=f (j g)) (v : N)
    (hpres : ∀g,f g∈M.comap (MulAut.conj (j v)).toMonoidHom ↔
      g∈M.comap (MulAut.conj (j v)).toMonoidHom) (g : N) :
    a g∈(M.comap j).comap (MulAut.conj v).toMonoidHom ↔
      g∈(M.comap j).comap (MulAut.conj v).toMonoidHom := by
  rw [←original_conjugate M j v]
  change j (a g)∈M.comap (MulAut.conj (j v)).toMonoidHom ↔
    j g∈M.comap (MulAut.conj (j v)).toMonoidHom
  rw [hword]
  exact hpres (j g)
end Feit.ConjugatedSubgroupRootR7
