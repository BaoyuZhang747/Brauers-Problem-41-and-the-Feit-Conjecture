import Feit.CarterSplitFieldCardinalityR20
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.FieldTheory.Finite.Basic

/-! The original structural prime is the characteristic of the pinned field.
Every field automorphism has period dividing its prime-field degree, and the
same period fixes the original generated root subgroups. No whole-group
generation or torus faithfulness assertion is supplied or concluded. -/
noncomputable section
open scoped Classical
namespace Feit.CarterSplitFieldPeriodR21
open CarterSplitRootCarrierR14

private theorem automorphism_pow_eq_one {k : Type*} [Field k] [Fintype k]
    {p n : ℕ} [Fact p.Prime] [CharP k p]
    (hcard : Fintype.card k = p ^ n) (sigma : k ≃+* k) : sigma ^ n = 1 := by
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  let t : k ≃ₐ[ZMod p] k :=
    { sigma with
      commutes' := fun z => RingHom.congr_fun
        (Subsingleton.elim (sigma.toRingHom.comp (algebraMap (ZMod p) k))
          (algebraMap (ZMod p) k)) z }
  have hd : Module.finrank (ZMod p) k = n := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
    calc
      p ^ Module.finrank (ZMod p) k = Fintype.card k := by
        simpa only [ZMod.card] using
          (Module.card_eq_pow_finrank (K := ZMod p) (V := k)).symm
      _ = p ^ n := hcard
  let f := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k
  have hf : f ^ n = 1 := by
    rw [← hd, ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (ZMod p) k]
    exact pow_orderOf_eq_one f
  obtain ⟨i, hi⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) k).surjective t
  have ht : t ^ n = 1 := by
    rw [← hi, ← pow_mul, Nat.mul_comm, pow_mul, hf, one_pow]
  ext x
  have hx := congrArg (fun e : k ≃ₐ[ZMod p] k => e x) ht
  have hcoe : (t : k → k) = (sigma : k → k) := rfl
  simpa only [AlgEquiv.coe_pow, RingAut.coe_pow, AlgEquiv.one_apply,
    RingAut.one_apply, hcoe] using hx

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)

include hBN pin in
theorem characteristic (a : I) : CharP k p := by
  letI : Fact p.Prime := ⟨hBN.prime⟩
  obtain ⟨n, _, hn⟩ := CarterSplitFieldCardinalityR20.card_eq_prime_pow C hBN pin a
  exact charP_of_card_eq_prime_pow hn

variable (F : FieldAction C pin)

theorem on_root_parameters_pow (n : ℕ) (a : I) (t : k) :
    (F.phi ^ n) (pin.x a (Multiplicative.ofAdd t)) =
      pin.x a (Multiplicative.ofAdd ((F.sigma ^ n) t)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ', MulAut.mul_apply, ih, F.on_root_parameters,
        pow_succ', RingAut.mul_apply]

theorem fixed_generatedRoots_of_sigma_pow {n : ℕ} (hsigma : F.sigma ^ n = 1)
    (A : Set I) (g : G) (hg : g ∈ C.generatedRoots A) : (F.phi ^ n) g = g := by
  have hle : C.generatedRoots A ≤
      MonoidHom.eqLocus (F.phi ^ n).toMonoidHom (MonoidHom.id G) := by
    rw [RootCoordinates.generatedRoots]
    refine iSup_le fun a => iSup_le fun _ => ?_
    intro x hx
    rw [← pin.range_eq a] at hx
    obtain ⟨t, rfl⟩ := hx
    change (F.phi ^ n) (pin.x a t) = pin.x a t
    simpa only [hsigma, RingAut.one_apply, _root_.ofAdd_toAdd] using
      on_root_parameters_pow C pin F n a (Multiplicative.toAdd t)
  exact hle hg

include hBN in
theorem exists_period_on_generatedRoots (a : I) :
    ∃ n : ℕ, 0 < n ∧ Fintype.card k = p ^ n ∧ F.sigma ^ n = 1 ∧
      ∀ (A : Set I) (g : G), g ∈ C.generatedRoots A → (F.phi ^ n) g = g := by
  letI : Fact p.Prime := ⟨hBN.prime⟩
  letI : CharP k p := characteristic C hBN pin a
  obtain ⟨n, hn, hcard⟩ := CarterSplitFieldCardinalityR20.card_eq_prime_pow C hBN pin a
  have hsigma : F.sigma ^ n = 1 := automorphism_pow_eq_one hcard F.sigma
  exact ⟨n, hn, hcard, hsigma, fixed_generatedRoots_of_sigma_pow C pin F hsigma⟩

end Feit.CarterSplitFieldPeriodR21
