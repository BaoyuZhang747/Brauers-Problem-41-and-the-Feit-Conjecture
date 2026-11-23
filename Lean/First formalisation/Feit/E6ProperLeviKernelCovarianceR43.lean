import Feit.E6ProperLeviNonsplitPowerR43

/-! The original multiplication at e6_proper_levi.tex:430--434.
The field map is an endomorphism, while the graph action is used only
on kernel coordinates. Its covariance with the ACTUAL semidirect lift
is derived. No action of the finite field quotient on algebraic schemes
and no split quotient are assumed. The kernel is normal only in the
actual supplement B, which maps to the original semidirect coordinates. -/

noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6ProperLeviKernelCovarianceR43

/-- Multiply the original inner/graph coordinates. The relation a*b=c*a
retains the inner correction in c, rather than discarding it. -/
theorem actual_kernel_covariance
    {N E B M : Type*} [Group N] [CommGroup E] [Group B] [Monoid M]
    (rho : E →* MulAut N) (coord : B →* N ⋊[rho] E) (H : Subgroup B) [H.Normal]
    (I : N →* M) (D : H →* M) (graphPart : E → M) (t : M) (phi : E)
    (hD : ∀ b : H, D b = I (coord b.val).left * graphPart (coord b.val).right)
    (hnatural : ∀ n : N, t * I n = I (rho phi n) * t)
    (hgraph : ∀ (b : H) (n : N),
      graphPart (coord b.val).right * I n = I (rho (coord b.val).right n) * graphPart (coord b.val).right)
    (hcomm : ∀ b : H, t * graphPart (coord b.val).right = graphPart (coord b.val).right * t)
    (a : B) (y : N) (ha : coord a = (⟨y, phi⟩ : N ⋊[rho] E)) (b : H) :
    (I y * t) * D b = D (conjugationAction H a b) * (I y * t) := by
  let c : H := conjugationAction H a b
  have hright : (coord c.val).right = (coord b.val).right := by
    have he : coord c.val = coord a * coord b.val * (coord a)⁻¹ := by
      change coord (a * b.val * a⁻¹) = _
      simp only [map_mul, map_inv]
    rw [he]
    simp [SemidirectProduct.mul_right, SemidirectProduct.inv_right, mul_comm]
  have hab : coord a * coord b.val = coord c.val * coord a := by
    rw [← map_mul, ← map_mul]
    apply congrArg coord
    change a * b.val = (a * b.val * a⁻¹) * a
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  rw [ha] at hab
  have hleft := congrArg (fun z : N ⋊[rho] E => z.left) hab
  change y * rho phi (coord b.val).left = (coord c.val).left * rho (coord c.val).right y at hleft
  rw [hright] at hleft
  change (I y * t) * D b = D c * (I y * t)
  calc
    (I y * t) * D b = I y * (t * I (coord b.val).left) * graphPart (coord b.val).right := by
      rw [hD]
      simp only [mul_assoc]
    _ = (I y * I (rho phi (coord b.val).left)) * (t * graphPart (coord b.val).right) := by
      rw [hnatural]
      simp only [mul_assoc]
    _ = (I (coord c.val).left * I (rho (coord b.val).right y)) * (graphPart (coord b.val).right * t) := by
      rw [← map_mul, hleft, map_mul, hcomm]
    _ = (I (coord c.val).left * graphPart (coord b.val).right) * (I y * t) := by
      simp only [mul_assoc]
      rw [← mul_assoc (I (rho (coord b.val).right y)), ← hgraph b y]
      simp only [mul_assoc]
    _ = D c * (I y * t) := by rw [hD, hright]

/-- This is exactly the hpsi of the skew scheme-action construction. -/
theorem scheme_kernel_covariance
    (k : Type) [Field k] (G : Grp (Over (Spec (CommRingCat.of k))))
    {N E B : Type*} [Group N] [CommGroup E] [Group B]
    (rho : E →* MulAut N) (coord : B →* N ⋊[rho] E) (H : Subgroup B) [H.Normal]
    (inner : N →* End G) (K : H →* Aut G) (graphPart : E → End G)
    (F0 : End G) (phi : E)
    (hK : ∀ b : H, (K b).hom = inner (coord b.val).left * graphPart (coord b.val).right)
    (hnatural : ∀ n : N, F0 * inner n = inner (rho phi n) * F0)
    (hgraph : ∀ (b : H) (n : N), graphPart (coord b.val).right * inner n =
      inner (rho (coord b.val).right n) * graphPart (coord b.val).right)
    (hcomm : ∀ b : H, F0 * graphPart (coord b.val).right = graphPart (coord b.val).right * F0)
    (a : B) (y : N) (ha : coord a = (⟨y, phi⟩ : N ⋊[rho] E)) (b : H) :
    (K b).hom ≫ (inner y * F0) = (inner y * F0) ≫
      (K (conjugationAction H a b)).hom := by
  exact actual_kernel_covariance rho coord H inner ((Aut.toEnd G).comp K)
    graphPart F0 phi hK hnatural hgraph hcomm a y ha b

end Feit.E6ProperLeviKernelCovarianceR43
