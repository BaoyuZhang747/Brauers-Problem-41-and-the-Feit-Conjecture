import Feit.CarterGammaMovingR15
import Feit.CarterGammaCharacterR15
import Feit.CarterFieldGammaR14
import Feit.CarterRelativePositiveSignsR15
import Feit.CarterAdditiveGalleryR15

/-! The actual field-fixed source character identifies the moving Gamma.
Preservation of its positive relative system then propagates to every power
of the same normalizer element, using ambient coefficient signs. -/
noncomputable section
namespace Feit.CarterFieldGammaPowersR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterMovingRankOneR15 CarterRelativeActionR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)

theorem Gamma_moving_to_iff (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C) (w : D.W) (J K : Finset I)
    (hw : C.imageSimple w J = K) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) (a : I) :
    C.act w a ∈ Gamma C hgeo longest K (movedRho C hBN hroot w J K hw rho) ↔
      a ∈ Gamma C hgeo longest J rho := by
  subst K
  exact CarterGammaMovingR15.Gamma_moving_iff C hBN hroot hgeo longest w J rho a

theorem imageSimple_pow (J : Finset I) (u : D.W)
    (hu : C.imageSimple u J = J) (n : ℕ) : C.imageSimple (u ^ n) J = J := by
  induction n with
  | zero => simp [RootCoordinates.imageSimple, RootCoordinates.act]
  | succ n ih => rw [pow_succ', CarterAdditiveGalleryR15.imageSimple_mul, ih, hu]

variable (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (u : D.W)
  (hu : C.imageSimple u J = J) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hchar : ∀ l : C.levi J,
    (F.fieldRho J (movedRho C hBN hroot u J J hu rho)).character l = rho.character l)

include hchar in
theorem Gamma_moved_eq :
    Gamma C hgeo longest J (movedRho C hBN hroot u J J hu rho) =
      Gamma C hgeo longest J rho := by
  exact (F.Gamma_field hgeo longest J (movedRho C hBN hroot u J J hu rho)).symm.trans
    (CarterGammaCharacterR15.Gamma_eq C hgeo longest J
      (F.fieldRho J (movedRho C hBN hroot u J J hu rho)) rho hchar)

include hchar in
theorem act_mem_Gamma_iff (a : I) :
    C.act u a ∈ Gamma C hgeo longest J rho ↔ a ∈ Gamma C hgeo longest J rho := by
  have h := Gamma_moving_to_iff C hBN hroot hgeo longest u J J hu rho a
  rw [Gamma_moved_eq C hBN hroot hgeo longest F J u hu rho hchar] at h
  exact h

include hchar in
theorem act_pow_mem_and_positive (hJ : J ⊆ b.support)
    (hpositive : Set.MapsTo (relativeEquiv C J u hu)
      (positiveRelativeGamma C hgeo longest J rho)
      (positiveRelativeGamma C hgeo longest J rho))
    (a : I) (ha : a ∈ Gamma C hgeo longest J rho) (hp : b.IsPos a) (n : ℕ) :
    C.act (u ^ n) a ∈ Gamma C hgeo longest J rho ∧ b.IsPos (C.act (u ^ n) a) := by
  induction n with
  | zero => simpa [RootCoordinates.act] using And.intro ha hp
  | succ n ih =>
    have hm : C.act (u ^ (n + 1)) a = C.act u (C.act (u ^ n) a) := by
      simp [pow_succ', RootCoordinates.act]
    rw [hm]
    exact ⟨(act_mem_Gamma_iff C hBN hroot hgeo longest F J u hu rho hchar _).mpr ih.1,
      CarterRelativePositiveSignsR15.ambient_positive C hgeo longest J hJ rho rho
        u hu hpositive _ ih.1 ih.2⟩

include hchar in
theorem positiveRelativeGamma_pow (hJ : J ⊆ b.support)
    (hpositive : Set.MapsTo (relativeEquiv C J u hu)
      (positiveRelativeGamma C hgeo longest J rho)
      (positiveRelativeGamma C hgeo longest J rho)) (n : ℕ) :
    Set.MapsTo (relativeEquiv C J (u ^ n) (imageSimple_pow C J u hu n))
      (positiveRelativeGamma C hgeo longest J rho)
      (positiveRelativeGamma C hgeo longest J rho) := by
  rintro _ ⟨a, ha, rfl⟩
  have h := act_pow_mem_and_positive C hBN hroot hgeo longest F J u hu rho hchar
    hJ hpositive a ha.1 ha.2 n
  exact ⟨C.act (u ^ n) a, h, (relativeEquiv_root C J (u ^ n) _ a).symm⟩

end Feit.CarterFieldGammaPowersR15
