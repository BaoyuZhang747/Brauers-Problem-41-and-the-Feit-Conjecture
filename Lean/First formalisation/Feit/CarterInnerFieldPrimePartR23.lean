import Feit.CarterInnerFieldPowerR22

/-! The original torus has order prime to the defining prime. Consequently,
an inner power of the SAME original field action has exponent divisible by
the full defining-prime part of its order. In defining characteristic two this
derives the four-divisibility needed to remove the existing B^4 correction.
No prime-to-p rigidity, original Weyl period, or matrix identification follows. -/
noncomputable section
open scoped Classical
namespace Feit.CarterInnerFieldPrimePartR23
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hproduct : ReducedWordProduct C) (F : FieldAction C pin)

include hBN hproduct in
theorem order_dvd_exponent_mul_torus_card (m : ℕ) (g : G)
    (hinner : F.phi ^ m = MulAut.conj g) :
    orderOf F.phi ∣ m * Nat.card D.T := by
  let t : D.T := ⟨g,
    CarterInnerFieldPowerR22.field_power_inner_implementer_mem_torus
      C hBN pin hproduct F m g hinner⟩
  have ht : t ^ Nat.card D.T = 1 := pow_card_eq_one'
  have hg : g ^ Nat.card D.T = 1 := congrArg (fun x : D.T => (x : G)) ht
  apply orderOf_dvd_iff_pow_eq_one.mpr
  rw [pow_mul, hinner, ← map_pow, hg, map_one]

include hBN hproduct in
theorem prime_power_dvd_exponent_of_inner (m : ℕ) (g : G)
    (hinner : F.phi ^ m = MulAut.conj g) (r : ℕ)
    (horder : p ^ r ∣ orderOf F.phi) : p ^ r ∣ m := by
  exact (hBN.torus_pprime.pow_left r).dvd_of_dvd_mul_right
    (horder.trans (order_dvd_exponent_mul_torus_card C hBN pin hproduct F m g hinner))

include hBN hproduct in
theorem four_dvd_exponent_of_inner (hp : p = 2)
    (hfour : 4 ∣ orderOf F.phi) (m : ℕ) (g : G)
    (hinner : F.phi ^ m = MulAut.conj g) : 4 ∣ m := by
  have horder : p ^ 2 ∣ orderOf F.phi := by simpa only [hp, Nat.reducePow] using hfour
  simpa only [hp, Nat.reducePow] using
    prime_power_dvd_exponent_of_inner C hBN pin hproduct F m g hinner 2 horder

end Feit.CarterInnerFieldPrimePartR23
