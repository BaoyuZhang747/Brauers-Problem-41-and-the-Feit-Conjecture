import Feit.E7A1D6PrincipalFixedUpperR54
import Feit.E8FivePrincipalLowerSourceR55
import Mathlib.Data.Nat.Prime.Basic

/-! The SAME order-two principal torus line in the original odd E7 model.
The positive prime-field power law implies invariance; the toral source
has J=empty. Rational torus-duality identification remains explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6OriginalToralSourceR56
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CyclicLiftInflatedSourceR14 (lowerAction)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin)

/-- The original positive field action fixes the same order-two torus line. -/
theorem original_principal_invariant (theta : C.levi ∅ →* ℚˣ)
    (hp2 : p.Coprime 2) (hsquare : ∀ l, theta l ^ 2 = 1)
    (hFp : ∀ l, theta (lowerAction F.phi (C.levi ∅) 1 (F.levi_map ∅)
      (Subgroup.one_mem _) l) = theta l ^ p) :
    ∀ l, theta (lowerAction F.phi (C.levi ∅) 1 (F.levi_map ∅)
      (Subgroup.one_mem _) l) = theta l := by
  intro l
  obtain ⟨r, hr⟩ := Nat.coprime_two_right.mp hp2
  rw [hFp, hr, pow_add, pow_mul, hsquare l, one_pow, one_mul, pow_one]

end Feit.E7A1D6OriginalToralSourceR56
