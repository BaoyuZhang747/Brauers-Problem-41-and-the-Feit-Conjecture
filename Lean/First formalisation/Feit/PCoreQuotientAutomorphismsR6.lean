import Feit.NormalPCoreR6
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Every actual parabolic automorphism descends along its surjective
Levi projection when the computed kernel is its p-core. The selected
Levi subgroup need not itself be preserved inside the ambient group. -/

noncomputable section
namespace Feit.PCoreQuotientAutomorphismsR6
open NormalPCoreR6

variable {P L : Type*} [Group P] [Group L]
  (p : ℕ) (f : P →* L) (hf : Function.Surjective f)
  (hker : pCore p P=f.ker)

include hker in
theorem kernel_stable (a : MulAut P) : f.ker ≤ (f.comp a.toMonoidHom).ker := by
  intro x hx
  have hxcore : x ∈ pCore p P := hker.symm ▸ hx
  have hmap : a x ∈ pCore p P := pCore_map_le p a.toMonoidHom a.surjective ⟨x,hxcore,rfl⟩
  change a x ∈ f.ker
  exact hker ▸ hmap

def descendedHom (a : MulAut P) : L →* L :=
  f.liftOfSurjective hf ⟨f.comp a.toMonoidHom,kernel_stable p f hker a⟩

@[simp] theorem descendedHom_projection (a : MulAut P) (x : P) :
    descendedHom p f hf hker a (f x)=f (a x) := by
  simp only [descendedHom,MonoidHom.liftOfSurjective,MonoidHom.liftOfRightInverse_comp_apply,
    MonoidHom.comp_apply,MulEquiv.toMonoidHom_eq_coe,MonoidHom.coe_coe]

def descendedAut (a : MulAut P) : MulAut L where
  toFun := descendedHom p f hf hker a
  invFun := descendedHom p f hf hker a.symm
  left_inv y := by
    obtain ⟨x,rfl⟩ := hf y
    simp only [descendedHom_projection,MulEquiv.symm_apply_apply]
  right_inv y := by
    obtain ⟨x,rfl⟩ := hf y
    simp only [descendedHom_projection,MulEquiv.apply_symm_apply]
  map_mul' := (descendedHom p f hf hker a).map_mul

@[simp] theorem descendedAut_projection (a : MulAut P) (x : P) :
    descendedAut p f hf hker a (f x)=f (a x) :=
  descendedHom_projection p f hf hker a x

end Feit.PCoreQuotientAutomorphismsR6
