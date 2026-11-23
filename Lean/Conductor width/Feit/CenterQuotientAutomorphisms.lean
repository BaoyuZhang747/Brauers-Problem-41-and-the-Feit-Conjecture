import Feit.UniversalProductCover

/-! Actual automorphism descent through a surjective quotient by the whole center. -/
noncomputable section
namespace Feit.CenterQuotientAutomorphisms

variable {N Q : Type*} [Group N] [Group Q]
  (φ : N →* Q) (hφ : Function.Surjective φ) (hker : φ.ker = Subgroup.center N)

include hker in
theorem kernel_stable (a : MulAut N) : φ.ker ≤ (φ.comp a.toMonoidHom).ker := by
  intro n hn
  have hc : n ∈ Subgroup.center N := hker ▸ hn
  have ha : a n ∈ Subgroup.center N := (Subgroup.centerCongr a ⟨n,hc⟩).property
  change a n ∈ φ.ker
  exact hker.symm ▸ ha

/-- The induced homomorphism is constructed by actual surjective descent. -/
def descendedHom (a : MulAut N) : Q →* Q :=
  φ.liftOfSurjective hφ ⟨φ.comp a.toMonoidHom, kernel_stable φ hker a⟩

@[simp] theorem descendedHom_projection (a : MulAut N) (n : N) :
    descendedHom φ hφ hker a (φ n) = φ (a n) := by
  simp only [descendedHom, MonoidHom.liftOfSurjective, MonoidHom.liftOfRightInverse_comp_apply,
    MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe]

/-- Descent of the inverse automorphism is an actual inverse. -/
def descendedAut (a : MulAut N) : MulAut Q where
  toFun := descendedHom φ hφ hker a
  invFun := descendedHom φ hφ hker a.symm
  left_inv q := by
    obtain ⟨n,rfl⟩ := hφ q
    simp only [descendedHom_projection, MulEquiv.symm_apply_apply]
  right_inv q := by
    obtain ⟨n,rfl⟩ := hφ q
    simp only [descendedHom_projection, MulEquiv.apply_symm_apply]
  map_mul' := (descendedHom φ hφ hker a).map_mul

@[simp] theorem descendedAut_projection (a : MulAut N) (n : N) :
    descendedAut φ hφ hker a (φ n) = φ (a n) := descendedHom_projection φ hφ hker a n

/-- All automorphisms descend, with the multiplication law derived on the surjective image. -/
def automorphismHom : MulAut N →* MulAut Q where
  toFun := descendedAut φ hφ hker
  map_one' := by
    ext q
    obtain ⟨n,rfl⟩ := hφ q
    exact descendedAut_projection φ hφ hker 1 n
  map_mul' a b := by
    ext q
    obtain ⟨n,rfl⟩ := hφ q
    change descendedAut φ hφ hker (a*b) (φ n) =
      descendedAut φ hφ hker a (descendedAut φ hφ hker b (φ n))
    simp only [descendedAut_projection, MulAut.mul_apply]

@[simp] theorem automorphismHom_projection (a : MulAut N) (n : N) :
    automorphismHom φ hφ hker a (φ n) = φ (a n) := descendedAut_projection φ hφ hker a n

/-- Perfectness makes descent faithful, by uniqueness through the central kernel. -/
theorem automorphismHom_injective [Group.IsPerfect N] :
    Function.Injective (automorphismHom φ hφ hker) := by
  intro a b hab
  have hm : a.toMonoidHom = b.toMonoidHom := by
    apply perfect_lift_unique φ hker.le
    ext n
    change φ (a n) = φ (b n)
    rw [← automorphismHom_projection φ hφ hker a n,
      ← automorphismHom_projection φ hφ hker b n, hab]
  ext n
  exact congrArg (fun f : N →* N => f n) hm

end Feit.CenterQuotientAutomorphisms
