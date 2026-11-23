import Feit.CarterFieldGammaPowersR15
import Feit.CarterLiftGammaComparisonR15

/-! All literal lifts of powers of the original u have the same actual
character-labelled Gamma. The positive-system hypothesis can therefore be
used at every transported source in the original word argument. -/
noncomputable section
namespace Feit.CarterMovingPowerGammaR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterMovingRankOneR15 CarterRelativeActionR14 CarterArbitraryMovingThetaR15
open CarterFieldGammaPowersR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (u : D.W)
  (hu : C.imageSimple u J = J) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hchar : ∀ l : C.levi J,
    (F.fieldRho J (movedRho C hBN hroot u J J hu rho)).character l = rho.character l)

include hchar in
theorem act_pow_mem_Gamma_iff (n : ℕ) (a : I) :
    C.act (u ^ n) a ∈ Gamma C hgeo longest J rho ↔ a ∈ Gamma C hgeo longest J rho := by
  induction n with
  | zero => simp [RootCoordinates.act]
  | succ n ih =>
    have hm : C.act (u ^ (n + 1)) a = C.act u (C.act (u ^ n) a) := by
      simp [pow_succ', RootCoordinates.act]
    rw [hm, act_mem_Gamma_iff C hBN hroot hgeo longest F J u hu rho hchar, ih]

include hchar in
theorem Gamma_moved_pow_eq (n : ℕ) :
    Gamma C hgeo longest J
      (movedRho C hBN hroot (u ^ n) J J (imageSimple_pow C J u hu n) rho) =
        Gamma C hgeo longest J rho := by
  ext a
  obtain ⟨i, rfl⟩ := (C.act (u ^ n)).surjective a
  exact (Gamma_moving_to_iff C hBN hroot hgeo longest (u ^ n) J J
    (imageSimple_pow C J u hu n) rho i).trans
      (act_pow_mem_Gamma_iff C hBN hroot hgeo longest F J u hu rho hchar n i).symm

include hchar in
theorem Gamma_lift_pow_eq (n : ℕ) (m : D.N)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = u ^ n) :
    Gamma C hgeo longest J (transportedRho C J J (m : G)
      (inverse_levi_mem C hBN hroot J J (u ^ n)
        (imageSimple_pow C J u hu n) m hm) rho) = Gamma C hgeo longest J rho := by
  exact (CarterLiftGammaComparisonR15.Gamma_transported_eq_moved C hBN hroot hgeo
    longest J J (u ^ n) (imageSimple_pow C J u hu n) m hm rho).trans
      (Gamma_moved_pow_eq C hBN hroot hgeo longest F J u hu rho hchar n)

include hchar in
theorem positiveRelativeGamma_lift_pow_eq (n : ℕ) (m : D.N)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = u ^ n) :
    positiveRelativeGamma C hgeo longest J (transportedRho C J J (m : G)
      (inverse_levi_mem C hBN hroot J J (u ^ n)
        (imageSimple_pow C J u hu n) m hm) rho) =
      positiveRelativeGamma C hgeo longest J rho := by
  unfold positiveRelativeGamma
  rw [Gamma_lift_pow_eq C hBN hroot hgeo longest F J u hu rho hchar n m hm]

include hchar in
theorem positiveRelativeGamma_lift_pow_mapsTo (hJ : J ⊆ b.support)
    (hpositive : Set.MapsTo (relativeEquiv C J u hu)
      (positiveRelativeGamma C hgeo longest J rho)
      (positiveRelativeGamma C hgeo longest J rho))
    (n j : ℕ) (m : D.N)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = u ^ j) :
    Set.MapsTo (relativeEquiv C J (u ^ n) (imageSimple_pow C J u hu n))
      (positiveRelativeGamma C hgeo longest J (transportedRho C J J (m : G)
        (inverse_levi_mem C hBN hroot J J (u ^ j)
          (imageSimple_pow C J u hu j) m hm) rho))
      (positiveRelativeGamma C hgeo longest J rho) := by
  rw [positiveRelativeGamma_lift_pow_eq C hBN hroot hgeo longest F J u hu rho hchar j m hm]
  exact positiveRelativeGamma_pow C hBN hroot hgeo longest F J u hu rho hchar hJ hpositive n

end Feit.CarterMovingPowerGammaR15
