import Feit.EvenDOriginalRationalSymmetryR49

/-! Original D6 rationality of the SAME literal symmetry. A genuine
semilinear Frobenius fixes the selected vector and has the usual quadratic
and polar coefficient covariance. These raw laws derive commutation with
j_v; commutation of the resulting symmetry is not an input. The actual
rational one-space/base-extension identification remains separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalSymmetryFrobeniusR49
open EvenDOriginalRationalSymmetryR49

theorem original_symmetry_frobenius
    {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K) (Q : V → K) (v : V) (hvv : B v v=0)
    (sigma : K →+* K) (F : V →ₛₗ[sigma] V) (hFv : F v=v)
    (hQ : ∀ x, Q (F x)=sigma (Q x))
    (hB : ∀ x y, B (F x) (F y)=sigma (B x y)) :
    ∀ x, symmetry B Q v hvv (F x)=F (symmetry B Q v hvv x) := by
  have hQv : sigma (Q v)=Q v := (hQ v).symm.trans (congrArg Q hFv)
  intro x
  have hBv : B (F x) v=sigma (B x v) := by
    simpa only [hFv] using hB x v
  have hc : coefficient B Q v (F x)=sigma (coefficient B Q v x) := by
    simp only [coefficient_apply,map_div₀,hBv,hQv]
  simp only [symmetry_apply,map_add,map_smulₛₗ,hFv,hc]

#check original_symmetry_frobenius
end Feit.EvenDOriginalSymmetryFrobeniusR49
