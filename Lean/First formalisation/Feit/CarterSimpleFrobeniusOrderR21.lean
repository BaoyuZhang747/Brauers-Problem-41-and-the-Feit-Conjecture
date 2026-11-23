import Feit.CarterSimpleFieldPeriodR21
import Mathlib.Algebra.Ring.Action.End

/-! An actual root parametrization reflects periods of the original group
action into its field action. For the designated p-power field automorphism,
the finite-field Frobenius theorem identifies its order with the field degree.
The p-power law is explicit: it is not asserted for an arbitrary FieldAction.
An actual root index is retained, as in CarterSimpleFieldPeriodR21. -/
noncomputable section
open scoped Classical
namespace Feit.CarterSimpleFrobeniusOrderR21
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p)
  (hroot : RootTransporterCorrespondence C) (hproduct : ReducedWordProduct C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (F : FieldAction C pin)

theorem sigma_pow_eq_one_of_phi_pow (a : I) {n : ℕ}
    (hphi : F.phi ^ n = 1) : F.sigma ^ n = 1 := by
  ext t
  have h := CarterSplitFieldPeriodR21.on_root_parameters_pow C pin F n a t
  rw [hphi] at h
  change pin.x a (Multiplicative.ofAdd t) =
    pin.x a (Multiplicative.ofAdd ((F.sigma ^ n) t)) at h
  exact congrArg Multiplicative.toAdd (pin.injective a h).symm

include hBN in
theorem orderOf_sigma_eq_degree (a : I)
    (hFrob : ∀ t : k, F.sigma t = t ^ p) {f : ℕ}
    (hcard : Fintype.card k = p ^ f) : orderOf F.sigma = f := by
  letI : Fact p.Prime := ⟨hBN.prime⟩
  letI : CharP k p := CarterSplitFieldPeriodR21.characteristic C hBN pin a
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  let fr := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k
  have hfr : (fr : k ≃+* k) = F.sigma := by
    ext t
    change t ^ Fintype.card (ZMod p) = F.sigma t
    rw [ZMod.card, hFrob]
  have hdegree : Module.finrank (ZMod p) k = f := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
    calc
      p ^ Module.finrank (ZMod p) k = Fintype.card k := by
        simpa only [ZMod.card] using
          (Module.card_eq_pow_finrank (K := ZMod p) (V := k)).symm
      _ = p ^ f := hcard
  calc
    orderOf F.sigma = orderOf (fr : k ≃+* k) := congrArg orderOf hfr.symm
    _ = orderOf fr := orderOf_injective
      (MulSemiringAction.toRingAut (k ≃ₐ[ZMod p] k) k)
      AlgEquiv.coe_ringEquiv_injective fr
    _ = Module.finrank (ZMod p) k :=
      FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (ZMod p) k
    _ = f := hdegree

variable [hSimple : IsSimpleGroup G]

include hSimple hBN hroot hproduct in
theorem orderOf_phi_eq_sigma (a : I) : orderOf F.phi = orderOf F.sigma := by
  apply orderOf_eq_orderOf_iff.mpr
  intro n
  exact ⟨sigma_pow_eq_one_of_phi_pow C pin F a,
    CarterSimpleFieldPeriodR21.phi_pow_eq_one_of_sigma_pow
      C hBN hroot hproduct pin F a⟩

include hSimple hBN hroot hproduct in
theorem orderOf_phi_eq_degree (a : I)
    (hFrob : ∀ t : k, F.sigma t = t ^ p) {f : ℕ}
    (hcard : Fintype.card k = p ^ f) : orderOf F.phi = f := by
  exact (orderOf_phi_eq_sigma C hBN hroot hproduct pin F a).trans
    (orderOf_sigma_eq_degree C hBN pin F a hFrob hcard)

include hSimple hBN hroot hproduct in
theorem card_eq_prime_pow_orderOf_phi (a : I)
    (hFrob : ∀ t : k, F.sigma t = t ^ p) :
    0 < orderOf F.phi ∧ Fintype.card k = p ^ orderOf F.phi := by
  obtain ⟨f, hf, hcard⟩ :=
    CarterSplitFieldCardinalityR20.card_eq_prime_pow C hBN pin a
  have heq := orderOf_phi_eq_degree C hBN hroot hproduct pin F a hFrob hcard
  exact ⟨heq.symm ▸ hf, heq.symm ▸ hcard⟩

end Feit.CarterSimpleFrobeniusOrderR21
