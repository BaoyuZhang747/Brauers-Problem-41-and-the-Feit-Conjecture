import Feit.E8OriginalCentralTwistR49

/-! The actual inverted-split pair stabilizer in the SAME rational algebraic
Levi normalizer. The subgroup C is the normalizer lying over the fixed dual
parameter, with its literal root/torus membership dictionary. Each relevant
unipotent cusp is fixed by this subgroup (the principal character, unique D4
cusp, or either individually fixed E6 cusp). Central-series disjointness and
linear-factor cancellation are reused, not supplied as stabilizer outcomes.
The resulting relative group is the same image in H/K; the published
unipotent relative-Weyl identification must be attached to this image.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E8InvertedOriginalRelativeNormalizerR50
open E8OriginalCentralTwistR49

variable {H M T : Type*} [Group H] [Group M] [Finite M]
  (action : H →* MulAut M) (lambda rho : Irr M)
  (D : Source (T := T) action lambda rho)
  (C : Subgroup H)
  (hC : ∀ n, n ∈ C ↔ D.move n D.parameter = D.parameter)

include D hC in
/-- Exact intersection before the unipotent cuspidal fixation is used. -/
theorem original_stabilizer_intersection :
    stabilizer action lambda = C ⊓ stabilizer action rho := by
  apply le_antisymm
  · intro n hn
    exact ⟨(hC n).mpr (original_parameter_fixed action lambda rho D n hn),
      original_stabilizer_le action lambda rho D hn⟩
  · intro n hn m
    have hp := (hC n).mp hn.1
    have he : D.epsilon D.parameter (action n m) = D.epsilon D.parameter m := by
      simpa only [hp] using (D.line_covariance n D.parameter m).symm
    rw [D.twist, D.twist, he, hn.2 m]

variable (hfix : ∀ n : C, ∀ m, rho (action n m) = rho m)

include D hC hfix in
/-- The original twisted pair has the SAME parameter-normalizer stabilizer. -/
theorem original_stabilizer_eq : stabilizer action lambda = C := by
  rw [original_stabilizer_intersection action lambda rho D C hC]
  apply inf_eq_left.mpr
  intro n hn m
  exact hfix ⟨n, hn⟩ m

variable (K : Subgroup H) [K.Normal]

include D hC hfix in
/-- Equality in the actual normalizer/Levi quotient, not an abstract embedding. -/
theorem original_relative_image_eq :
    relativeWeyl action K lambda = C.map (QuotientGroup.mk' K) := by
  unfold relativeWeyl
  rw [original_stabilizer_eq action lambda rho D C hC hfix]

/-- Canonical identity-on-cosets equivalence to the precise centralizer image. -/
def originalRelativeEquiv :
    relativeWeyl action K lambda ≃* C.map (QuotientGroup.mk' K) :=
  MulEquiv.subgroupCongr (original_relative_image_eq action lambda rho D C hC hfix K)

@[simp] theorem originalRelativeEquiv_val (w : relativeWeyl action K lambda) :
    (originalRelativeEquiv action lambda rho D C hC hfix K w : H ⧸ K) = w := rfl

set_option pp.maxSteps 20000 in
#check original_stabilizer_intersection
set_option pp.maxSteps 20000 in
#check original_stabilizer_eq
set_option pp.maxSteps 20000 in
#check original_relative_image_eq
set_option pp.maxSteps 20000 in
#check originalRelativeEquiv
set_option pp.maxSteps 20000 in
#check originalRelativeEquiv_val
end Feit.E8InvertedOriginalRelativeNormalizerR50
