import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Logic.Function.Iterate

/-! Point-group rationality for the inner corrections in
exceptional_common.tex:82--91. Only ordinary group homomorphisms occur.
Surjectivity is an explicit point-map condition; no inverse Frobenius,
scheme-density statement or algebraic-centre recognition is asserted. -/
namespace Feit.CenterFreeEndomorphismRationalityR12

variable {G : Type*} [Group G]

/-- Commutation of an inner correction makes its Frobenius defect central. -/
theorem central_defect (F f : G →* G) (z : G)
    (hsurj : Function.Surjective (F.comp f))
    (hcomm : Function.Commute (F : G → G) (f : G → G))
    (hcorrect : Function.Commute (F : G → G) (fun x => z * f x * z⁻¹)) :
    z⁻¹ * F z ∈ Subgroup.center G := by
  have hconj (y : G) : F z * y * (F z)⁻¹ = z * y * z⁻¹ := by
    obtain ⟨x, hx⟩ := hsurj y
    have hc := hcorrect x
    change F (z * f x * z⁻¹) = z * f (F x) * z⁻¹ at hc
    simp only [map_mul, map_inv] at hc
    rw [← hcomm x] at hc
    change F (f x) = y at hx
    rwa [hx] at hc
  apply Subgroup.mem_center_iff.mpr
  intro y
  have hc := congrArg (fun t : G => z⁻¹ * t * F z) (hconj y)
  have hc' : (z⁻¹ * F z) * y = y * (z⁻¹ * F z) := by
    simpa [mul_assoc] using hc
  exact hc'.symm

/-- Trivial centre turns the same central defect into literal fixedness. -/
theorem fixed_of_corrected_commute (F f : G →* G) (z : G)
    (hcenter : Subgroup.center G = ⊥)
    (hsurj : Function.Surjective (F.comp f))
    (hcomm : Function.Commute (F : G → G) (f : G → G))
    (hcorrect : Function.Commute (F : G → G) (fun x => z * f x * z⁻¹)) :
    F z = z := by
  have hz := central_defect F f z hsurj hcomm hcorrect
  have hz' : z⁻¹ * F z = 1 := by
    simpa only [hcenter, Subgroup.mem_bot] using hz
  exact (inv_mul_eq_one.mp hz').symm

/-- In particular, an inner conjugation commuting with a surjective map
has a fixed conjugating element when the centre is trivial. -/
theorem fixed_of_inner_commute (F : G →* G) (z : G)
    (hcenter : Subgroup.center G = ⊥)
    (hsurj : Function.Surjective F)
    (hcomm : Function.Commute (F : G → G) (fun x => z * x * z⁻¹)) :
    F z = z := by
  exact fixed_of_corrected_commute F (MonoidHom.id G) z hcenter
    hsurj (by intro x; rfl) hcomm

/-- Equal return maps force the actual point conjugator to be fixed.
The intertwining equation is used in its given orientation. -/
theorem fixed_conjugator_of_equal_iterates (F f g : G →* G) (z : G) (m : ℕ)
    (hcenter : Subgroup.center G = ⊥)
    (hsurj : Function.Surjective F)
    (hconj : Function.Semiconj (fun x => z * x * z⁻¹) (f : G → G) (g : G → G))
    (hf : (f : G → G)^[m] = (F : G → G))
    (hg : (g : G → G)^[m] = (F : G → G)) :
    F z = z := by
  have hi := hconj.iterate_right m
  rw [hf, hg] at hi
  exact fixed_of_inner_commute F z hcenter hsurj (fun x => (hi x).symm)

end Feit.CenterFreeEndomorphismRationalityR12
