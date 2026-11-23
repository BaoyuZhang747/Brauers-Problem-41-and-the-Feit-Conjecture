import Feit.E8FiveOriginalTorusLowerR55
import Feit.CarterSimpleFrobeniusOrderR21
import Feit.TypeA4PairPositiveLiftR20

/-! Remove the original split principal period inputs on the SAME field
action, torus character and Weyl element. The actual root parameter and
p-Frobenius law determine the field period. The original order-five torus
diagrams force four-divisibility; a faithful actual Weyl action identifies
the SAME u with the retained positive lift and proves its fourth power.
No period, square-field, Xi or matched-pair outcome is supplied. Actual
root/torus/lattice identifications remain original application obligations. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8FiveOriginalPrincipalPeriodR55

open TypeA4PairGlueLatticeR20 TypeA4PairPositiveLiftR20

private theorem power_covariance_iterate {L : Type*} [Group L]
    (lam : L →* ℂˣ) (phi : MulAut L) (p : ℕ)
    (hpower : ∀ l, lam (phi l) = lam l ^ p) (n : ℕ) (l : L) :
    lam ((phi ^ n) l) = lam l ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, hpower, ih, ← pow_mul, Nat.pow_succ]

/-- Four-divisibility follows from the original order-five character and
its p-power covariance; it is not an input period assertion. -/
theorem four_dvd_of_order_five_covariance {L : Type*} [Group L]
    (lam : L →* ℂˣ) (hlam : orderOf lam = 5)
    (phi : MulAut L) (p f : ℕ)
    (hp : p % 5 = 2 ∨ p % 5 = 3)
    (hpower : ∀ l, lam (phi l) = lam l ^ p)
    (hperiod : phi ^ f = 1) : 4 ∣ f := by
  have hline : lam ^ (p ^ f) = lam ^ 1 := by
    apply MonoidHom.ext
    intro l
    change lam l ^ (p ^ f) = lam l ^ 1
    rw [← power_covariance_iterate lam phi p hpower f l, hperiod]
    simp
  have hmod : (p ^ f) % 5 = 1 := by
    have h := (pow_inj_mod (x := lam)).mp hline
    simpa only [hlam, Nat.one_mod] using h
  have hz : (p : ZMod 5) ^ f = 1 := by
    calc
      (p : ZMod 5) ^ f = (((p ^ f) % 5 : ℕ) : ZMod 5) := by
        rw [ZMod.natCast_mod, Nat.cast_pow]
      _ = 1 := by rw [hmod]; norm_num
  have hporder : orderOf (p : ZMod 5) = 4 := by
    have hcast : (p : ZMod 5) = ((p % 5 : ℕ) : ZMod 5) :=
      (ZMod.natCast_mod p 5).symm
    rcases hp with hp | hp
    · rw [hcast, hp]
      exact orderOf_eq_prime_pow (x := (2 : ZMod 5)) (p := 2) (n := 1)
        (by decide) (by decide)
    · rw [hcast, hp]
      exact orderOf_eq_prime_pow (x := (3 : ZMod 5)) (p := 2) (n := 1)
        (by decide) (by decide)
  rw [← hporder]
  exact orderOf_dvd_of_pow_eq_one hz

/-- Faithfulness is on the actual Weyl action on the SAME glued lattice,
not on its finite torus quotient or on lambda alone. -/
theorem positive_lift_weyl_four {W : Type*} [Group W]
    (action : W →* Equiv.Perm glued) (faithful : Function.Injective action)
    (u : W) (e : ℕ) (hactual : action u = gluedPositiveLift.toEquiv ^ e) :
    u ^ 4 = 1 := by
  apply faithful
  rw [map_pow, map_one, hactual, ← pow_mul, Nat.mul_comm e 4,
    pow_mul, gluedPositiveLift_four, one_pow]

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p)
  (hroot : RootTransporterCorrespondence C) (hproduct : ReducedWordProduct C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin)

private theorem phiLevi_pow_val (J : Finset I) (n : ℕ) (l : C.levi J) :
    (((F.phiLevi J) ^ n) l : G) = (F.phi ^ n) (l : G) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ', MulAut.mul_apply, F.phiLevi_val, ih]

variable [hSimple : IsSimpleGroup G]

include hSimple hBN hroot hproduct in
/-- Exact period data for B3's original principal actor consumer. The
surjective quotient, primitive evaluation and field/normalizer diagrams
are the same data used there before selecting Xi. -/
theorem original_principal_period_data
    (aRoot : I) (f : ℕ) (hFrob : ∀ t : k, F.sigma t = t ^ p)
    (hcard : Fintype.card k = p ^ f)
    (u : D.W) (hu : C.imageSimple u ∅ = ∅)
    (pi : Multiplicative glued →* C.levi ∅) (hpi : Function.Surjective pi)
    (lam : C.levi ∅ →* ℂˣ) {ζ : ℂˣ} (hζ : IsPrimitiveRoot ζ 5)
    (hline : ∀ x : glued,
      lam (pi (Multiplicative.ofAdd x)) =
        (TypeA4PairOrderFivePointR20.point hζ x).toMul)
    (hp : p % 5 = 2 ∨ p % 5 = 3)
    (hPhi : ∀ x : glued, F.phiLevi ∅ (pi (Multiplicative.ofAdd x)) =
      pi (Multiplicative.ofAdd (p • x)))
    (hN : ∀ x : glued,
      CarterMovingLeviEquivR15.leviEquiv C hBN hroot u ∅ ∅ hu
        (pi (Multiplicative.ofAdd x)) =
      pi (Multiplicative.ofAdd
        ((gluedPositiveLift.toEquiv ^ E8FiveOriginalTorusLowerR55.positiveExponent p) x)))
    (weylAction : D.W →* Equiv.Perm glued)
    (hfaithful : Function.Injective weylAction)
    (hactual : weylAction u =
      gluedPositiveLift.toEquiv ^ E8FiveOriginalTorusLowerR55.positiveExponent p) :
    orderOf F.phi = f ∧ 4 ∣ f ∧ u ^ 4 = 1 ∧ u ^ f = 1 ∧
      IsSquare (Fintype.card k) ∧ 4 ∣ orderOf F.phi := by
  have horder := CarterSimpleFrobeniusOrderR21.orderOf_phi_eq_degree
    C hBN hroot hproduct pin F aRoot hFrob hcard
  have hphi : F.phi ^ f = 1 := by
    rw [← horder]
    exact pow_orderOf_eq_one F.phi
  have hlocal : (F.phiLevi ∅) ^ f = 1 := by
    apply MulEquiv.ext
    intro l
    apply Subtype.ext
    change (((F.phiLevi ∅) ^ f) l : G) = (l : G)
    rw [phiLevi_pow_val C F, hphi]
    rfl
  obtain ⟨hlam, hpower, _⟩ :=
    E8FiveOriginalTorusLowerR55.original_torus_actions pi hpi lam hζ hline p hp
      (F.phiLevi ∅) (CarterMovingLeviEquivR15.leviEquiv C hBN hroot u ∅ ∅ hu)
      hPhi hN
  have hfour : 4 ∣ f :=
    four_dvd_of_order_five_covariance lam hlam (F.phiLevi ∅) p f hp hpower hlocal
  have hu4 : u ^ 4 = 1 :=
    positive_lift_weyl_four weylAction hfaithful u _ hactual
  have huf : u ^ f = 1 := by
    obtain ⟨n, hn⟩ := hfour
    rw [hn, pow_mul, hu4, one_pow]
  have hsquare : IsSquare (Fintype.card k) := by
    obtain ⟨n, hn⟩ := hfour
    refine ⟨p ^ (2 * n), ?_⟩
    rw [hcard, hn, ← pow_add]
    congr 1
    omega
  exact ⟨horder, hfour, hu4, huf, hsquare, horder.symm ▸ hfour⟩

end Feit.E8FiveOriginalPrincipalPeriodR55
