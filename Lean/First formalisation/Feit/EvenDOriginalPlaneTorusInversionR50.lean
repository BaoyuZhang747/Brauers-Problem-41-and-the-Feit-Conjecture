import Feit.EvenDOriginalGraphTorusCorrectionR50
import Mathlib.GroupTheory.OrderOfElement

/-! Original D6 same-plane step, even_d_levi lines199--205.
Taylor11.4's universal geometric two-dimensional matrix model has diagonal
torus elements and their off-diagonal coset. The SAME constructed order-two
symmetry cannot be diagonal in characteristic two, hence inverts that torus.
The model is over the algebraic closure: finite rational torus points, which
can be trivial at q=2, are not used to infer a geometric identity. Actual
rational-plane and product-torus coordinate attachment remains separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalPlaneTorusInversionR50

theorem original_plane_symmetry_inverts
    {K A : Type*} [Field K] [CharP K 2] [Group A]
    (iota : Kˣ →* A) (hiota : Function.Injective iota)
    (swap : A)
    (hflip : ∀ a : Kˣ, swap*iota a*swap⁻¹=iota a⁻¹)
    (hcoordinates : ∀ g : A, ∃ a : Kˣ, g=iota a ∨ g=iota a*swap)
    (j : A) (horder : orderOf j=2) :
    (∃ a : Kˣ, j=iota a*swap) ∧
      ∀ t : Kˣ, j*iota t*j⁻¹=iota t⁻¹ := by
  have hj2 : j^2=1 := by rw [←horder,pow_orderOf_eq_one]
  have hjne : j≠1 := by
    intro he
    have ho : (1 : ℕ)=2 := by simpa only [he,orderOf_one] using horder
    exact (by decide : (1 : ℕ)≠2) ho
  obtain ⟨a,ha | ha⟩ := hcoordinates j
  · have ha2 : a^2=1 := by
      apply hiota
      rw [map_pow,←ha,hj2,map_one]
    have hfield : (a : K)^2=1 := by
      simpa only [Units.val_pow_eq_pow_val,Units.val_one] using
        congrArg (fun u : Kˣ => (u : K)) ha2
    have ha1 : a=1 := by
      apply Units.ext
      rcases sq_eq_one_iff.mp hfield with h | h
      · exact h
      · simpa only [CharTwo.neg_eq,Units.val_one] using h
    exact False.elim (hjne (ha.trans (by rw [ha1,map_one])))
  · refine ⟨⟨a,ha⟩,?_⟩
    intro t
    rw [ha]
    calc
      (iota a*swap)*iota t*(iota a*swap)⁻¹=
          iota a*(swap*iota t*swap⁻¹)*(iota a)⁻¹ := by group
      _=iota a*iota t⁻¹*(iota a)⁻¹ := by rw [hflip]
      _=iota (a*t⁻¹*a⁻¹) := by simp only [map_mul,map_inv]
      _=iota t⁻¹ := by
        congr 1
        rw [mul_comm a t⁻¹,mul_assoc,mul_inv_cancel,mul_one]

#check original_plane_symmetry_inverts
end Feit.EvenDOriginalPlaneTorusInversionR50
