import Feit.E6OriginalSplitLineR38
import Feit.E6OriginalLowerConclusionR38
import Feit.E6OriginalCarrierFieldsR38

/-! Native split specialization c=b=alpha=1 of the E6 cyclotomic-subgroup
lemma (i). The SAME L, diagonal subgroup, original graph/field elements and
line lambda are preserved throughout the two retained cyclic constructions.
The original cyclic embedding/separation and actor geometry remain inputs;
no supplement, properness, extension line or output field is an input. -/
noncomputable section
open scoped Pointwise IsMulCommutative
namespace Feit.E6SplitTrivialPhaseLowerR44
open CyclicNormCarrier

variable {A : Type*} [Group A] [Finite A]

private theorem adjoin_one : IntermediateField.adjoin ℚ {(1 : ℂ)} = ⊥ := by
  apply le_antisymm _ bot_le
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  rcases Set.mem_singleton_iff.mp hx with rfl
  exact (⊥ : IntermediateField ℚ ℂ).one_mem

/-- The exact generated lower subgroup and line, with trivial graph/field
phase, have the same full and restricted field as the original lambda. -/
theorem exists_same_lower (S D D0 L Delta : Subgroup A)
    [S.Normal] [D.Normal] [D0.Normal] [IsMulCommutative L] [IsMulCommutative Delta]
    (gamma phi : A) (f : ℕ)
    (hSD : S ⊔ Delta = D) (hD0 : D ⊔ Subgroup.zpowers gamma = D0)
    (hLS : L ≤ S) (hcomm : ∀ l : L, ∀ d : Delta, Commute (l : A) (d : A))
    (hdisjoint : L ⊓ Delta = ⊥)
    (hgammaL : gamma ∈ Subgroup.centralizer (L : Set A))
    (hgammaDelta : gamma ∈ Subgroup.normalizer (Delta : Set A))
    (hphiL : phi ∈ Subgroup.centralizer (L : Set A))
    (hphiDelta : phi ∈ Subgroup.normalizer (Delta : Set A))
    (hgp : Commute gamma phi) (hgamma2 : gamma ^ 2 = 1) (hphif : phi ^ f = 1)
    (hperiodGamma : period D gamma = 2) (hperiodPhi : period D0 phi = f)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' D0 phi) = ⊤)
    (hnoncomm : ¬ IsMulCommutative S) (lambda : L →* ℂˣ) :
    let C := L ⊔ Delta
    let H0 := carrier C gamma
    let H := carrier H0 phi
    S ⊔ H = ⊤ ∧ H ⊓ S = L ⊔ (Delta ⊓ S) ∧ H ⊓ S < S ∧
      ∃ Y : H →* ℂˣ,
        (∀ l : L, Y (Subgroup.inclusion
          (le_sup_left.trans ((le_carrier C gamma).trans (le_carrier H0 phi))) l) = lambda l) ∧
        Y (Subgroup.inclusion (le_carrier H0 phi) (generator C gamma)) = 1 ∧
        Y (generator H0 phi) = 1 ∧
        characterField (fun x => (Y x : ℂ)) = characterField (fun l => (lambda l : ℂ)) ∧
        characterField (fun x : (H ⊓ S : Subgroup A) =>
          (Y (Subgroup.inclusion inf_le_left x) : ℂ)) =
            characterField (fun l => (lambda l : ℂ)) := by
  let C : Subgroup A := L ⊔ Delta
  let H0 := carrier C gamma
  let H := carrier H0 phi
  have hS : S ≤ D := by rw [← hSD]; exact le_sup_left
  have hDelta : Delta ≤ D := by rw [← hSD]; exact le_sup_right
  have hCD : C ≤ D := sup_le (hLS.trans hS) hDelta
  have hDD0 : D ≤ D0 := by rw [← hD0]; exact le_sup_left
  have hgD0 : gamma ∈ D0 := by
    rw [← hD0]
    exact Subgroup.mem_sup_right (Subgroup.mem_zpowers gamma)
  obtain ⟨beta, hbetaL, hbetaDelta, hbetaField⟩ :=
    E6OriginalBaseLineR38.exists_base_line L Delta hcomm hdisjoint lambda
  obtain ⟨hgNorm, hgInv⟩ := E6OriginalBaseLineR38.invariant L Delta hcomm
    gamma hgammaL hgammaDelta lambda beta hbetaL hbetaDelta
  obtain ⟨hpNorm, hpInv⟩ := E6OriginalBaseLineR38.invariant L Delta hcomm
    phi hphiL hphiDelta lambda beta hbetaL hbetaDelta
  obtain ⟨hHD, beta0, hbeta0, hbetaGamma, Y, hY0, hYphi⟩ :=
    E6OriginalSplitLineR38.split_line D D0 C hDD0 hCD gamma phi f hgD0
      hgNorm hpNorm hgp.symm hperiodGamma hgamma2 hperiodPhi 1 hphif
      beta 1 1 (by simp) (by simp) hgInv hpInv
  have hCH : C ≤ H := (le_carrier C gamma).trans (le_carrier H0 phi)
  have hD0H : D0 ⊔ H = ⊤ := ambient_cover D0 H0 phi hgen
  have hDH : D ⊔ H = ⊤ := by
    have hz : Subgroup.zpowers gamma ≤ H :=
      (show Subgroup.zpowers gamma ≤ H0 from le_sup_right).trans (le_carrier H0 phi)
    calc
      D ⊔ H = (D ⊔ Subgroup.zpowers gamma) ⊔ H := by
        rw [sup_assoc, sup_eq_right.mpr hz]
      _ = D0 ⊔ H := by rw [hD0]
      _ = ⊤ := hD0H
  have hMC : H ⊓ S ≤ C := by
    rw [← hHD]
    exact inf_le_inf_left H hS
  have hintersection : H ⊓ S = L ⊔ (Delta ⊓ S) := by
    calc
      H ⊓ S = (H ⊓ D) ⊓ S := by rw [inf_assoc, inf_eq_right.mpr hS]
      _ = C ⊓ S := by rw [hHD]
      _ = L ⊔ (Delta ⊓ S) := E6OriginalLowerConclusionR38.lower_intersection L Delta S hLS hcomm
  have hYB : ∀ c : C, Y (Subgroup.inclusion hCH c) = beta c := by
    intro c
    exact (hY0 (Subgroup.inclusion (le_carrier C gamma) c)).trans (hbeta0 c)
  have hfield0 : characterField (fun x => (beta0 x : ℂ)) =
      characterField (fun l => (lambda l : ℂ)) := by
    rw [E6OriginalCarrierFieldsR38.carrier_field C gamma beta beta0 1 hbeta0 hbetaGamma]
    simpa only [Units.val_one, adjoin_one, sup_bot_eq] using hbetaField
  have hfield : characterField (fun x => (Y x : ℂ)) =
      characterField (fun l => (lambda l : ℂ)) := by
    rw [E6OriginalCarrierFieldsR38.carrier_field H0 phi beta0 Y 1 hY0 hYphi]
    simpa only [Units.val_one, adjoin_one, sup_bot_eq] using hfield0
  refine ⟨E6OriginalLowerConclusionR38.original_cover S Delta D H hSD
      ((show Delta ≤ C from le_sup_right).trans hCH) hDH,
    hintersection, E6OriginalLowerConclusionR38.lower_proper H S L Delta hcomm hMC hnoncomm,
    Y, ?_, (hY0 (generator C gamma)).trans hbetaGamma, hYphi, hfield, ?_⟩
  · intro l
    exact (hYB (Subgroup.inclusion (show L ≤ C from le_sup_left) l)).trans (hbetaL l)
  · exact E6OriginalLowerConclusionR38.lower_field H S C L hCH le_sup_left hLS hMC
      lambda beta Y hYB hbetaL hbetaField

end Feit.E6SplitTrivialPhaseLowerR44
