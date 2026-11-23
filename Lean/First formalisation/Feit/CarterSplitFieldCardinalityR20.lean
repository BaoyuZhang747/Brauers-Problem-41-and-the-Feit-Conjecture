import Feit.CarterRootCardinalityR14

/-! The original root parametrization identifies the finite field cardinality
with a positive power of the SAME structural prime. No cardinality or
Frobenius-order identification is supplied. -/
noncomputable section
namespace Feit.CarterSplitFieldCardinalityR20
open CarterSplitRootCarrierR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p)

include hBN

theorem rootGroup_isPGroup (a : I) : IsPGroup p (C.rootGroup a) := by
  have hs : IsPGroup p (C.simpleRootGroup (C.rootTransporter a).2) :=
    hBN.U_pgroup.to_inf_left
  exact hs.map
    (MulAut.conj (C.representative (C.rootTransporter a).1)).toMonoidHom

theorem card_eq_prime_pow {k : Type*} [Field k] [Fintype k]
    (pin : SplitFieldPinning C k) (a : I) :
    ∃ n : ℕ, 0 < n ∧ Fintype.card k = p ^ n := by
  letI : Fact p.Prime := ⟨hBN.prime⟩
  obtain ⟨n, hn⟩ := (rootGroup_isPGroup C hBN a).exists_card_eq
  have hcard : Fintype.card k = p ^ n := (pin.rootGroup_card a).symm.trans hn
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · have hlt : 1 < Fintype.card k := Fintype.one_lt_card
    rw [hcard, pow_zero] at hlt
    exact (lt_irrefl 1 hlt).elim
  · exact ⟨n, hnpos, hcard⟩

end Feit.CarterSplitFieldCardinalityR20
