import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! The actual nilpotent operator on a generalized eigenspace. Its kernels
are identified, on their original vectors, with the ambient generalized
eigen-kernels. Stabilization and nilpotence use proved library results;
there is no Jordan-basis or classification input in this construction. -/

noncomputable section
namespace Feit.GeneralizedEigenNilpotentR3

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

abbrev space (f : Module.End K V) (a : K) : Submodule K V := f.maxGenEigenspace a

theorem operator_invariant (f : Module.End K V) (a : K) :
    Set.MapsTo f (space f a) (space f a) :=
  Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) a

theorem shift_invariant (f : Module.End K V) (a : K) :
    ∀ v ∈ space f a, (f - a • (1 : Module.End K V)) v ∈ space f a :=
  Module.End.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f a) a

def restriction (f : Module.End K V) (a : K) : Module.End K (space f a) :=
  (f - a • 1).restrict (shift_invariant f a)

@[simp] theorem restriction_apply (f : Module.End K V) (a : K) (v : space f a) :
    (restriction f a v : V) = f v.val - a • v.val := rfl

theorem restriction_pow_apply (f : Module.End K V) (a : K) (k : ℕ) (v : space f a) :
    (((restriction f a) ^ k) v : V) = ((f - a • 1) ^ k) v.val := by
  rw [restriction, Module.End.pow_restrict]
  rfl

theorem kernel_le_space (f : Module.End K V) (a : K) (k : ℕ) :
    LinearMap.ker ((f - a • 1) ^ k) ≤ space f a := by
  rw [← Module.End.genEigenspace_nat]
  exact (f.genEigenspace a).monotone le_top

/-- The maps in both directions retain the literal ambient vector. -/
def powerKernelEquiv (f : Module.End K V) (a : K) (k : ℕ) :
    LinearMap.ker ((restriction f a) ^ k) ≃ₗ[K]
      LinearMap.ker ((f - a • 1) ^ k) where
  toFun v := ⟨v.val.val, by
    change ((f - a • 1) ^ k) v.val.val = 0
    rw [← restriction_pow_apply f a k v.val]
    exact congrArg Subtype.val v.property⟩
  invFun w := ⟨⟨w.val, kernel_le_space f a k w.property⟩, by
    apply Subtype.ext
    rw [restriction_pow_apply]
    exact w.property⟩
  left_inv v := by apply Subtype.ext; rfl
  right_inv w := by apply Subtype.ext; rfl
  map_add' v w := rfl
  map_smul' b v := rfl

theorem finrank_power_kernel (f : Module.End K V) (a : K) (k : ℕ) :
    Module.finrank K (LinearMap.ker ((restriction f a) ^ k)) =
      Module.finrank K (LinearMap.ker ((f - a • 1) ^ k)) :=
  (powerKernelEquiv f a k).finrank_eq

section FiniteDimensional
variable [FiniteDimensional K V]

theorem space_eq_stabilized_kernel (f : Module.End K V) (a : K) :
    space f a = LinearMap.ker ((f - a • 1) ^ Module.finrank K V) := by
  rw [space, Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
    Module.End.genEigenspace_nat]

theorem restriction_pow_finrank (f : Module.End K V) (a : K) :
    (restriction f a) ^ Module.finrank K V = 0 := by
  ext v
  rw [restriction_pow_apply]
  exact (le_of_eq (space_eq_stabilized_kernel f a)) v.property

theorem restriction_isNilpotent (f : Module.End K V) (a : K) :
    IsNilpotent (restriction f a) :=
  ⟨Module.finrank K V, restriction_pow_finrank f a⟩

theorem finrank_space (f : Module.End K V) (a : K) :
    Module.finrank K (space f a) =
      Module.finrank K (LinearMap.ker ((f - a • 1) ^ Module.finrank K V)) := by
  rw [space_eq_stabilized_kernel]

end FiniteDimensional
end Feit.GeneralizedEigenNilpotentR3
