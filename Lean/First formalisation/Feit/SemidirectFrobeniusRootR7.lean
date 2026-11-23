import Feit.OrderedNormLeftAdjustmentR7
import Mathlib.GroupTheory.SemidirectProduct

/-! The full group-by-automorphism semidirect product retains central defects.
Rationality follows from equality here, not equality of inner automorphisms. -/
noncomputable section
namespace Feit.SemidirectFrobeniusRootR7
open CorrectedAutomorphismNormR6 OrderedNormLeftAdjustmentR7
variable (G : Type*) [Group G]

abbrev Envelope := SemidirectProduct G (MulAut G) (MonoidHom.id (MulAut G))

def element (x : G) (f : MulAut G) : Envelope G := ⟨x,f⟩

theorem element_power (x : G) (f : MulAut G) (r : ℕ) :
    (element G x f)^r=element G (orderedNorm f x r) (f^r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ',ih]
    apply SemidirectProduct.ext
    · rfl
    · exact (pow_succ' f r).symm

theorem element_power_root (f F : MulAut G) (r : ℕ) (hroot : f^r=F) (x : G) :
    (element G x f)^r=element G (orderedNorm f x r) F := by
  rw [element_power,hroot]

theorem power_eq_iff_norm_one (f F : MulAut G) (r : ℕ) (hroot : f^r=F) (x : G) :
    (element G x f)^r=element G 1 F ↔ orderedNorm f x r=1 := by
  rw [element_power_root G f F r hroot]
  constructor
  · exact fun h => congrArg SemidirectProduct.left h
  · intro h
    rw [h]

theorem rational_of_exact_power (f F : MulAut G) (r : ℕ) (hroot : f^r=F)
    (x : G) (hx : (element G x f)^r=element G 1 F) : F x=x :=
  norm_one_fixed f F r hroot x ((power_eq_iff_norm_one G f F r hroot x).mp hx)

theorem conjugate_element (f : MulAut G) (u : G) :
    element G u 1*element G 1 f*(element G u 1)⁻¹=element G (u*(f u)⁻¹) f := by
  apply SemidirectProduct.ext
  · change u*1*f (u⁻¹)=u*(f u)⁻¹
    rw [mul_one,map_inv]
  · change 1*f*1⁻¹=f
    simp

theorem exact_rational_conjugacy (f F : MulAut G) (r : ℕ) (hroot : f^r=F)
    (x : G) (hx : (element G x f)^r=element G 1 F)
    (hLang : Function.Surjective (fun u : G => u⁻¹*f u)) :
    F x=x ∧ ∃ u : G, F u=u ∧ u*(f u)⁻¹=x ∧
      element G u 1*element G 1 f*(element G u 1)⁻¹=element G x f := by
  have hn := (power_eq_iff_norm_one G f F r hroot x).mp hx
  obtain ⟨u,hu,he,_⟩ := rational_conjugator f F r hroot x hn hLang
  refine ⟨rational_of_exact_power G f F r hroot x hx,u,hu,he,?_⟩
  rw [conjugate_element,he]

end Feit.SemidirectFrobeniusRootR7
