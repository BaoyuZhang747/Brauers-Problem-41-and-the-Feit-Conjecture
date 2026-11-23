import Feit.LangFixedTransporterR3

/-! Surjective Lang on an actual group descends to an actual homomorphism
kernel when every fixed determinant has a fixed lift. The SAME target and
Lang orientation are retained. Both surjectivity premises are explicit;
no connectedness, classical-group or published interpretation is added. -/

noncomputable section
namespace Feit.LangDeterminantKernelR6

variable {G D : Type*} [Group G] [Group D]
  (F : MulAut G) (FD : MulAut D) (det : G →* D)
  (hcomm : ∀ g, det (F g) = FD (det g))

include hcomm in
theorem solution_determinant_fixed (a x : G) (ha : det a = 1)
    (hx : x⁻¹ * F x = a) : FD (det x) = det x := by
  have he := congrArg det hx
  rw [map_mul, map_inv, hcomm, ha] at he
  calc
    FD (det x) = det x * ((det x)⁻¹ * FD (det x)) := by simp
    _ = det x * 1 := by rw [he]
    _ = det x := mul_one _

theorem fixed_lift_adjustment (a x c : G) (hx : x⁻¹ * F x = a)
    (hc : F c = c) (hdet : det c = det x) :
    det (c⁻¹ * x) = 1 ∧ (c⁻¹ * x)⁻¹ * F (c⁻¹ * x) = a := by
  constructor
  · simp only [map_mul, map_inv, hdet, inv_mul_cancel]
  · simpa only [mul_inv_rev, inv_inv, map_mul, map_inv, hc,
      mul_assoc, mul_inv_cancel_left] using hx

include hcomm in
theorem exists_kernel_solution
    (hLang : Function.Surjective (fun x : G => x⁻¹ * F x))
    (hfixed : ∀ b : D, FD b = b → ∃ c : G, F c = c ∧ det c = b)
    (a : G) (ha : det a = 1) :
    ∃ x : G, det x = 1 ∧ x⁻¹ * F x = a := by
  obtain ⟨x,hx⟩ := hLang a
  obtain ⟨c,hc,hdet⟩ := hfixed (det x)
    (solution_determinant_fixed F FD det hcomm a x ha hx)
  exact ⟨c⁻¹*x, fixed_lift_adjustment F det a x c hx hc hdet⟩

end Feit.LangDeterminantKernelR6
