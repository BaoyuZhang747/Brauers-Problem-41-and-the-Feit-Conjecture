import Feit.CarterMovingPowerGammaR15

/-! Pair stability identifies the actual lifted source Gamma. The original
positive-system condition also preserves signs under u inverse, by finite
order and the proved positive-power theorem. Neither equality is an input. -/
noncomputable section
open scoped Classical
namespace Feit.CarterPairPositiveSignsR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterArbitraryMovingThetaR15 CarterMovingRankOneR15
open CarterLiftGammaComparisonR15 CarterMovingLeviEquivR15
open CarterFieldGammaPowersR15 CarterRelativeActionR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)

theorem moved_character_eq_of_pair (J : Finset I) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) (v : D.W)
    (hpair : pairStabilizes C J rho v) (l : C.levi J) :
    (movedRho C hBN hroot v J J hpair.1 rho).character l = rho.character l := by
  obtain ⟨hinv, hchar⟩ := hpair.2
  unfold movedRho
  rw [CarterMovingPairStabilizerR15.character_pullback]
  have hl : (leviEquiv C hBN hroot v J J hpair.1).symm l =
      ⟨(C.representative v)⁻¹ * (l : G) * C.representative v, hinv l⟩ :=
    Subtype.ext (leviEquiv_symm_val C hBN hroot J J v hpair.1 l)
  exact (congrArg rho.character hl).trans (hchar l)

theorem Gamma_lift_eq_of_pair (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C) (J : Finset I) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) (v : D.W)
    (hpair : pairStabilizes C J rho v) (m : D.N)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = v) :
    Gamma C hgeo longest J (transportedRho C J J (m : G)
        (inverse_levi_mem C hBN hroot J J v hpair.1 m hm) rho) =
      Gamma C hgeo longest J rho := by
  exact (Gamma_transported_eq_moved C hBN hroot hgeo longest J J v hpair.1 m hm rho).trans
    (CarterGammaCharacterR15.Gamma_eq C hgeo longest J _ rho
      (moved_character_eq_of_pair C hBN hroot J rho v hpair))

theorem inverse_ambient_positive (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C)
    {F : Type*} [Field F] [Fintype F] {pin : SplitFieldPinning C F}
    (phi : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
    (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (hchar : ∀ l : C.levi J,
      (phi.fieldRho J (movedRho C hBN hroot u J J hu rho)).character l = rho.character l)
    (hpositive : Set.MapsTo (relativeEquiv C J u hu)
      (positiveRelativeGamma C hgeo longest J rho)
      (positiveRelativeGamma C hgeo longest J rho))
    (a : I) (ha : a ∈ Gamma C hgeo longest J rho) (hp : b.IsPos a) :
    b.IsPos (C.act u⁻¹ a) := by
  have huinv : u ^ (orderOf u - 1) = u⁻¹ := by
    apply mul_left_cancel (a := u)
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr
      (orderOf_pos u).ne'), pow_orderOf_eq_one, mul_inv_cancel]
  have h := (act_pow_mem_and_positive C hBN hroot hgeo longest phi J u hu rho hchar
    hJ hpositive a ha hp (orderOf u - 1)).2
  rw [huinv] at h
  exact h

end Feit.CarterPairPositiveSignsR16
