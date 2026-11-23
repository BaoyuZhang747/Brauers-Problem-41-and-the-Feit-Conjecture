import Feit.E8FivePrincipalLowerSourceR55
import Feit.TypeA4PairOrderFivePointR20

/-! Original finite-torus attachment for the split order-five principal line.
The same lattice quotient and primitive-root evaluation identify lambda.
Field and normalizer covariance are diagrams on that quotient, not desired
character powers or an extension. Retained positive-lift laws derive those
powers, the order and root kernel; the lower extension is then constructed.
Identification of these diagrams with the original E8 torus/root/duality
data remains internal, as do HC, full actors and exhaustive cover dispatch. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8FiveOriginalTorusLowerR55

open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4PairOrderFivePointR20 TypeA4PairPositiveLiftR20
open TypeADiagonalLatticesR8 E8FivePrincipalLowerSourceR55

/-- The positive lift acts by two, so use its cube for p=2 and itself for p=3. -/
def positiveExponent (p : ℕ) : ℕ := if p % 5 = 2 then 3 else 1

private theorem positiveExponent_residue (p : ℕ) (hp : p % 5 = 2 ∨ p % 5 = 3) :
    (2 ^ positiveExponent p) % 5 = inverseExponent p := by
  rcases hp with hp | hp
  · norm_num [positiveExponent, inverseExponent, hp]
  · norm_num [positiveExponent, inverseExponent, hp]

section Torus
variable {L : Type*} [Group L]
  (pi : Multiplicative glued →* L) (hpi : Function.Surjective pi)
  (lam : L →* ℂˣ) {ζ : ℂˣ} (hζ : IsPrimitiveRoot ζ 5)
  (hline : ∀ x : glued,
    lam (pi (Multiplicative.ofAdd x)) = (point hζ x).toMul)

include hpi hline in
private theorem line_order : orderOf lam = 5 := by
  have hfive : lam ^ 5 = 1 := by
    apply MonoidHom.ext
    intro l
    obtain ⟨x, rfl⟩ := hpi l
    change lam (pi (Multiplicative.ofAdd x.toAdd)) ^ 5 = 1
    rw [hline]
    exact congrArg Additive.toMul (DFunLike.congr_fun (point_five_nsmul hζ) x.toAdd)
  have hnontrivial : lam ≠ 1 := by
    intro h
    apply point_ne_zero hζ
    apply AddMonoidHom.ext
    intro x
    change (point hζ x).toMul = 1
    rw [← hline x, h]
    rfl
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime hfive hnontrivial

include hpi hline in
private theorem field_power (p : ℕ) (phi : MulAut L)
    (hPhi : ∀ x : glued, phi (pi (Multiplicative.ofAdd x)) =
      pi (Multiplicative.ofAdd (p • x))) :
    ∀ l : L, lam (phi l) = lam l ^ p := by
  intro l
  obtain ⟨x, rfl⟩ := hpi l
  change lam (phi (pi (Multiplicative.ofAdd x.toAdd))) =
    lam (pi (Multiplicative.ofAdd x.toAdd)) ^ p
  rw [hPhi, hline, hline]
  exact congrArg Additive.toMul (map_nsmul (point hζ) p x.toAdd)

include hpi hline in
private theorem normalizer_power (p : ℕ) (hp : p % 5 = 2 ∨ p % 5 = 3)
    (n : MulAut L)
    (hN : ∀ x : glued, n (pi (Multiplicative.ofAdd x)) =
      pi (Multiplicative.ofAdd ((gluedPositiveLift.toEquiv ^ positiveExponent p) x))) :
    ∀ l : L, lam (n l) = lam l ^ inverseExponent p := by
  have ho := line_order pi hpi lam hζ hline
  have he : lam ^ (2 ^ positiveExponent p) = lam ^ inverseExponent p := by
    calc
      _ = lam ^ ((2 ^ positiveExponent p) % orderOf lam) :=
        (pow_mod_orderOf lam _).symm
      _ = _ := by rw [ho, positiveExponent_residue p hp]
  intro l
  obtain ⟨x, rfl⟩ := hpi l
  change lam (n (pi (Multiplicative.ofAdd x.toAdd))) =
    lam (pi (Multiplicative.ofAdd x.toAdd)) ^ inverseExponent p
  rw [hN, hline, point_positiveLift_unit_power, ← hline x.toAdd]
  exact DFunLike.congr_fun he (pi (Multiplicative.ofAdd x.toAdd))

include hpi hline in
/-- Both power hypotheses and the order are consequences of the SAME diagrams. -/
theorem original_torus_actions (p : ℕ) (hp : p % 5 = 2 ∨ p % 5 = 3)
    (phi n : MulAut L)
    (hPhi : ∀ x : glued, phi (pi (Multiplicative.ofAdd x)) =
      pi (Multiplicative.ofAdd (p • x)))
    (hN : ∀ x : glued, n (pi (Multiplicative.ofAdd x)) =
      pi (Multiplicative.ofAdd ((gluedPositiveLift.toEquiv ^ positiveExponent p) x))) :
    orderOf lam = 5 ∧
    (∀ l : L, lam (phi l) = lam l ^ p) ∧
    (∀ l : L, lam (n l) = lam l ^ inverseExponent p) :=
  ⟨line_order pi hpi lam hζ hline,
    field_power pi hpi lam hζ hline p phi hPhi,
    normalizer_power pi hpi lam hζ hline p hp n hN⟩

include hline in
/-- The original evaluation has exactly the retained A4+A4 root kernel. -/
theorem original_annihilated_roots (x : glued) :
    (lam (pi (Multiplicative.ofAdd x)) = 1 ∧ pairForm x.val x.val = 2) ↔
      (∃ i j : Fin 5, i ≠ j ∧ x.val = (root (Fin 5) i j, 0)) ∨
        (∃ i j : Fin 5, i ≠ j ∧ x.val = (0, root (Fin 5) i j)) := by
  rw [hline]
  exact annihilated_roots hζ x

end Torus

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (u : D.W) (hu : C.imageSimple u ∅ = ∅)
  (pi : Multiplicative glued →* C.levi ∅) (hpi : Function.Surjective pi)
  (lam : C.levi ∅ →* ℂˣ) {ζ : ℂˣ} (hζ : IsPrimitiveRoot ζ 5)
  (hline : ∀ x : glued, lam (pi (Multiplicative.ofAdd x)) = (point hζ x).toMul)
  (hp : p % 5 = 2 ∨ p % 5 = 3)
  (hPhi : ∀ x : glued, F.phiLevi ∅ (pi (Multiplicative.ofAdd x)) =
    pi (Multiplicative.ofAdd (p • x)))
  (hN : ∀ x : glued,
    CarterMovingLeviEquivR15.leviEquiv C hBN hroot u ∅ ∅ hu
      (pi (Multiplicative.ofAdd x)) =
    pi (Multiplicative.ofAdd ((gluedPositiveLift.toEquiv ^ positiveExponent p) x)))

include hpi hline hp hPhi hN in
/-- Select the original Xi once, before the same-W Hecke construction.
Neither orderOf lambda, its power actions, fixation, cuspidality nor Xi is input. -/
theorem exists_original_torus_lower_extension
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1) :
    Cuspidal C ∅ (linearCharacterRepresentation lam) ∧
    ∃ Xi : Representation ℂ (carrier F.phi (C.levi ∅) (C.representative u))
        (Fin 1 → ℂ),
      ∀ l : C.levi ∅,
        Xi (lowerHom F.phi (C.levi ∅) (C.representative u) l) =
          linearCharacterRepresentation lam l := by
  obtain ⟨ho, hfp, hn⟩ := original_torus_actions pi hpi lam hζ hline p hp
    (F.phiLevi ∅) (CarterMovingLeviEquivR15.leviEquiv C hBN hroot u ∅ ∅ hu) hPhi hN
  exact E8FivePrincipalLowerSourceR55.exists_original_principal_lower_extension
    C hBN hroot F u hu lam ho hp hfp hn r horder hweyl

end Feit.E8FiveOriginalTorusLowerR55
