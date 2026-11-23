import Feit.CarterTransportedIrreducibleR15
import Feit.CarterMovingPairStabilizerR15
import Feit.CarterGammaCharacterR15

/-! The literal prefix lift and the chosen representative give the same
character and Gamma on the actual target Levi. Their source-side torus defect
acts by inner conjugation on the original representation. -/
noncomputable section
namespace Feit.CarterLiftGammaComparisonR15
open CarterSplitRootCarrierR14 CarterArbitraryMovingThetaR15
open CarterOriginalBaseFactProposalsR14
open CarterMovingLeviEquivR15 CarterMovingRankOneR15 CarterRepresentativeDefectR15

theorem character_maps_right_factor {A k V : Type*} [Group A] [Field k]
    [AddCommGroup V] [Module k V] (L M : Subgroup A)
    (rho : Representation k L V) (f g : M →* L) (n m : A) (t : L)
    (heq : m = n * (t : A))
    (hf : ∀ l : M, (f l : A) = m⁻¹ * (l : A) * m)
    (hg : ∀ l : M, (g l : A) = n⁻¹ * (l : A) * n) (l : M) :
    Representation.character (rho.comp f) l = Representation.character (rho.comp g) l := by
  rw [CarterMovingPairStabilizerR15.character_pullback,
    CarterMovingPairStabilizerR15.character_pullback]
  have harg : f l = t⁻¹ * g l * (t⁻¹)⁻¹ := by
    apply Subtype.ext
    change (f l : A) = (t : A)⁻¹ * (g l : A) * ((t : A)⁻¹)⁻¹
    rw [hf, hg, heq]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  rw [harg]
  exact rho.char_conj _ t⁻¹

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)

theorem leviEquiv_symm_val (J K : Finset I) (w : D.W)
    (hw : C.imageSimple w J = K) (l : C.levi K) :
    ((leviEquiv C hBN hroot w J K hw).symm l : G) =
      (C.representative w)⁻¹ * (l : G) * C.representative w := by
  have he := congrArg (fun x : C.levi K => (x : G))
    ((leviEquiv C hBN hroot w J K hw).apply_symm_apply l)
  rw [leviEquiv_val] at he
  change C.representative w * ((leviEquiv C hBN hroot w J K hw).symm l : G) *
    (C.representative w)⁻¹ = (l : G) at he
  calc
    _ = (C.representative w)⁻¹ *
        (C.representative w * ((leviEquiv C hBN hroot w J K hw).symm l : G) *
          (C.representative w)⁻¹) * C.representative w := by group
    _ = _ := by rw [he]

theorem transported_character_eq_moved (J K : Finset I) (w : D.W)
    (hw : C.imageSimple w J = K) (m : D.N)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = w) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) (l : C.levi K) :
    (transportedRho C J K (m : G)
      (inverse_levi_mem C hBN hroot J K w hw m hm) rho).character l =
      (movedRho C hBN hroot w J K hw rho).character l := by
  obtain ⟨t, ht⟩ := exists_torus_factor C m w hm
  unfold transportedRho movedRho
  refine character_maps_right_factor (C.levi J) (C.levi K) rho _ _
    (C.representative w) (m : G) (Subgroup.inclusion (torus_le_levi C J) t)
    ht ?_ ?_ l
  · intro x
    change (m : G)⁻¹ * (x : G) * ((m : G)⁻¹)⁻¹ =
      (m : G)⁻¹ * (x : G) * (m : G)
    rw [inv_inv]
  · intro x
    exact leviEquiv_symm_val C hBN hroot J K w hw x

theorem Gamma_transported_eq_moved (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C) (J K : Finset I) (w : D.W)
    (hw : C.imageSimple w J = K) (m : D.N)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = w) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    Gamma C hgeo longest K (transportedRho C J K (m : G)
        (inverse_levi_mem C hBN hroot J K w hw m hm) rho) =
      Gamma C hgeo longest K (movedRho C hBN hroot w J K hw rho) :=
  CarterGammaCharacterR15.Gamma_eq C hgeo longest K _ _
    (transported_character_eq_moved C hBN hroot J K w hw m hm rho)

end Feit.CarterLiftGammaComparisonR15
