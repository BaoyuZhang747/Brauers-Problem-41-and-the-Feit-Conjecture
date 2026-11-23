import Feit.E6SplitTrivialPhaseLowerR44
import Feit.E6CyclicSubgroupR38

/-! Split part(i) of the E6 cyclotomic-subgroup lemma on the SAME original
cyclic generator and graph/field actors. The prescribed faithful line is
constructed by the retained cyclic theorem, then the native phase-one
carrier assembly derives the supplement and both exact cyclotomic fields.
The original generator/order/separation and actor dictionaries remain
explicit; neither a lower line nor its output field is an input. -/
noncomputable section
open scoped Pointwise IsMulCommutative
namespace Feit.E6SplitCyclotomicLowerR44
open CyclicNormCarrier

variable {A : Type*} [Group A] [Finite A]

theorem exists_original_lower (S D D0 Delta : Subgroup A)
    [S.Normal] [D.Normal] [D0.Normal] [IsMulCommutative Delta]
    (a0 gamma phi : A) (ell f : ℕ) (hell : 0 < ell) (ha0 : orderOf a0 = ell)
    (hSD : S ⊔ Delta = D) (hD0 : D ⊔ Subgroup.zpowers gamma = D0)
    (haS : a0 ∈ S)
    (hcomm : ∀ l : Subgroup.zpowers a0, ∀ d : Delta, Commute (l : A) (d : A))
    (hdisjoint : Subgroup.zpowers a0 ⊓ Delta = ⊥)
    (hgammaL : gamma ∈ Subgroup.centralizer (Subgroup.zpowers a0 : Set A))
    (hgammaDelta : gamma ∈ Subgroup.normalizer (Delta : Set A))
    (hphiL : phi ∈ Subgroup.centralizer (Subgroup.zpowers a0 : Set A))
    (hphiDelta : phi ∈ Subgroup.normalizer (Delta : Set A))
    (hgp : Commute gamma phi) (hgamma2 : gamma ^ 2 = 1) (hphif : phi ^ f = 1)
    (hperiodGamma : period D gamma = 2) (hperiodPhi : period D0 phi = f)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' D0 phi) = ⊤)
    (hnoncomm : ¬ IsMulCommutative S) :
    let L := Subgroup.zpowers a0
    let C := L ⊔ Delta
    let H0 := carrier C gamma
    let H := carrier H0 phi
    S ⊔ H = ⊤ ∧ H ⊓ S = L ⊔ (Delta ⊓ S) ∧ H ⊓ S < S ∧
      ∃ Y : H →* ℂˣ,
        Y (Subgroup.inclusion (le_carrier H0 phi) (generator C gamma)) = 1 ∧
        Y (generator H0 phi) = 1 ∧
        characterField (fun x => (Y x : ℂ)) = cyclotomicField ell ∧
        characterField (fun x : (H ⊓ S : Subgroup A) =>
          (Y (Subgroup.inclusion inf_le_left x) : ℂ)) = cyclotomicField ell := by
  obtain ⟨lambda, hlambda, hfield⟩ := E6CyclicSubgroupR38.prescribed_line a0 ell hell ha0
  obtain ⟨hcover, hinter, hproper, Y, hYL, hYgamma, hYphi, hYfield, hYMfield⟩ :=
    E6SplitTrivialPhaseLowerR44.exists_same_lower S D D0 (Subgroup.zpowers a0) Delta
      gamma phi f hSD hD0 (Subgroup.zpowers_le.mpr haS) hcomm hdisjoint
      hgammaL hgammaDelta hphiL hphiDelta hgp hgamma2 hphif hperiodGamma hperiodPhi
      hgen hnoncomm lambda
  exact ⟨hcover, hinter, hproper, Y, hYgamma, hYphi,
    hYfield.trans hfield, hYMfield.trans hfield⟩

end Feit.E6SplitCyclotomicLowerR44
