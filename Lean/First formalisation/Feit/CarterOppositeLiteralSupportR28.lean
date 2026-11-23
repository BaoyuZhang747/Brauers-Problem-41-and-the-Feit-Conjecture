import Feit.CarterOppositeSourceEvenPowerR27
import Feit.CarterCoefficientSupportR15

/-! The prescribed corrected opposition operator has its literal Weyl support.
The original source Xi, lift n, field action and coinduced carrier are retained.
No support-line uniqueness, invertibility or centrality is assumed. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterOppositeLiteralSupportR28
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14 CarterNegativeBaseR16
open CarterOppositionQuotientR24 CarterOppositionRadicalExchangeR25
open CyclicLiftQuotientR14 CyclicLiftSourceTransportR14
open CarterOppositeSourceEvenPowerR27 CarterCoefficientSupportR15 CoinductionSupport
open RadicalSemilinearReturnR13 RadicalAverageTranslationR14

private theorem theta_transport_supportedUnit_eq_zero
    {K G V : Type*} [Field K] [Group G] [Fintype G]
    [AddCommGroup V] [Module K V]
    (P U : Subgroup G) (hUP : U ≤ P) (X : Representation K P V)
    (a : MulAut G) (hP : P.map a.toMonoidHom = P)
    (T : Module.End K V) (n : G) (v : V) (x : G)
    (hx : ¬ ∃ p : P, ∃ q : P, x = (p : G) * n * (q : G)) :
    theta (K := K) U n (transport a T (supportedUnit P X v).val) x = 0 := by
  have hterm (u : U) :
      transport a T (supportedUnit P X v).val (n⁻¹ * (u : G) * x) = 0 := by
    have hp : a.symm (n⁻¹ * (u : G) * x) ∉ P := by
      intro hp
      have hm : n⁻¹ * (u : G) * x ∈ P := by
        rw [← hP]
        exact ⟨a.symm (n⁻¹ * (u : G) * x), hp, a.apply_symm_apply _⟩
      apply hx
      refine ⟨⟨(u : G)⁻¹, hUP (U.inv_mem u.property)⟩,
        ⟨n⁻¹ * (u : G) * x, hm⟩, ?_⟩
      group
    change T ((supportedUnit P X v).val (a.symm (n⁻¹ * (u : G) * x))) = 0
    rw [supportedUnit_apply, dif_neg hp, map_zero]
  rw [theta_apply]
  simp_rw [hterm]
  simp only [Finset.sum_const_zero, smul_zero]

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (longest : StandardLongestChoices C) (J : Finset I) (hJ : J ⊆ b.support)
  (hminus : ∀ a : I, P.root (C.act C.longest a) = -P.root a)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (n : D.N) (hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n = opposition C longest J)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (hpos : LeviSplit (C.levi J) (C.radical b J)) {d : ℕ}
  (Xi : Representation ℂ (carrier F.phi (C.levi J) (n : G)) (Fin d → ℂ))
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) (n : G) l) = rho l)

local notation "L" => C.levi J
local notation "Uplus" => C.radical b J
local notation "Uminus" => C.radical (negativeBase P b) J
local notation "Pplus" => C.parabolic b J
local notation "Pminus" => C.parabolic (negativeBase P b) J
local notation "hneg" => negative_split C longest J hJ hminus hBN hroot n hn hpos
local notation "hnorm" => lift_normalizes_levi C longest J hJ hminus hBN hroot n hn
local notation "CP" => Representation.coindV (Subgroup.subtype Pplus) (rho.comp hpos.projection)
local notation "K0" => rawCorrected C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext

theorem rawCorrected_value (f : CP) :
    (K0 f).val = CarterThetaCoefficientReturnR14.rationalTheta (K := ℂ) Uplus (n : G)
      (Nat.card Uplus : ℚ) (transport F.phi (sourceUnit F.phi L (n : G) Xi).val f.val) := by
  letI : (Subgroup.subgroupOf Uplus Pplus).Normal := hpos.normal
  letI : (Subgroup.subgroupOf Uminus Pminus).Normal := LeviSplit.normal hneg
  exact CyclicLiftCorrectedCarrierR14.corrected_value
    L Pplus Uplus Pminus Uminus le_sup_left le_sup_right hpos.disjoint hpos.product
    le_sup_left le_sup_right (LeviSplit.disjoint hneg) (LeviSplit.product hneg)
    rho F.phi (n : G) (F.levi_map J) (hnorm) Xi hext
    (by simpa only [action_lift] using
      action_positive_parabolic_map C longest J hJ hminus hBN hroot n hn F)
    (by
      intro x hx
      rw [action_lift, ← action_positive_radical_map C longest J hJ hminus hBN hroot n hn F]
      exact ⟨x, hx, rfl⟩)
    (Nat.card Uplus : ℚ) f

theorem rawCorrected_supportedUnit_eq_zero (v : Fin d → ℂ) (x : G)
    (hx : ¬ ∃ p : Pplus, ∃ q : Pplus, x = (p : G) * (n : G) * (q : G)) :
    (K0 (supportedUnit Pplus (rho.comp hpos.projection) v)).val x = 0 := by
  rw [rawCorrected_value]
  change ((Nat.card Uplus : ℚ) : ℂ) •
    theta Uplus (n : G)
      (transport F.phi (sourceUnit F.phi L (n : G) Xi).val
        (supportedUnit Pplus (rho.comp hpos.projection) v).val) x = 0
  rw [theta_transport_supportedUnit_eq_zero Pplus Uplus le_sup_right
    (rho.comp hpos.projection) F.phi (F.parabolic_map b J)
    (sourceUnit F.phi L (n : G) Xi).val (n : G) v x hx, smul_zero]

end Feit.CarterOppositeLiteralSupportR28
