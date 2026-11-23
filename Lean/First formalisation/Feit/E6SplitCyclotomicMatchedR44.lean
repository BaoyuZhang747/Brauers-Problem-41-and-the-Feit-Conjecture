import Feit.E6SplitCyclotomicLowerR44
import Feit.E6InvolutionGaussFieldR44
import Feit.E6KFixedOriginalInflationR38

/-! Attach the SAME upper extension to the constructed split cyclotomic
lower subgroup and line. The selected upper field is included in the literal
lower field by the native Gauss attachment. The precise original actor map,
normal restriction and cover-character identification remain explicit.
The upper witness/field input is supplied by the native original Hecke
construction; it is not treated as cited background or a whole-E6 proof. -/
noncomputable section
open scoped Pointwise IsMulCommutative
namespace Feit.E6SplitCyclotomicMatchedR44
open CyclicNormCarrier E6InvolutionGaussFieldR44
open CentralInflationGeometryR11 CentralInflationTransportR34

variable {A N : Type} [Group A] [Finite A] [Group N] [Finite N]

theorem same_upper_matched (S D D0 Delta : Subgroup A)
    [S.Normal] [D.Normal] [D0.Normal] [IsMulCommutative Delta]
    (a0 gamma phi : A) (p f : ℕ) [NeZero p] (hp : 0 < lowerPeriod p)
    (ha0 : orderOf a0 = lowerPeriod p)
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
    (hnoncomm : ¬ IsMulCommutative S)
    (heval : let b : ℂ := (2 : ℂ)⁻¹ * ((Finset.Icc 1 (p - 1)).sum
        (fun j => ((CanonicalCyclicExtension.primitiveRoot p : cyclotomicClosure) : ℂ) ^ (j ^ 2)))
      2 * b + 1 = (Real.sqrt p : ℂ) ∨ 2 * b + 1 = Complex.I * (Real.sqrt p : ℂ))
    (mu : PartitionJordanStringsR3.PartitionOf 6) (X : Irr A)
    (hXfield : X.field ≤ E6InvolutionCoefficientChoiceR44.coefficientField (p ^ f) mu)
    (rho : OrdinaryIrreducibleCharacter S)
    (hXrho : (X : A → ℂ) ∘ S.subtype = rho.character)
    (B : Subgroup (MulAut N)) (hB : ∀ n : N, MulAut.conj n ∈ B)
    (e : A ≃* B) (hS : S.map e.toMonoidHom = innerSubgroup B hB)
    (chi : OrdinaryIrreducibleCharacter N)
    (hchi : ∀ n, X (e.symm (innerMap B hB n)) = chi.character n)
    (hA : BrauerRealisationInput A) (hBA : BrauerRealisationInput B)
    (hSub : ∀ U : Subgroup A, BrauerRealisationInput U)
    (hBSub : ∀ U : Subgroup B, BrauerRealisationInput U) :
    ∃ P : CyclotomicMatchedPairRealization N chi B,
      P.pair.alpha.field = lowerField p ∧ P.pair.alpha.degree = 1 := by
  let L := Subgroup.zpowers a0
  let C := L ⊔ Delta
  let H0 := carrier C gamma
  let H := carrier H0 phi
  obtain ⟨hcover, hinter, hproper, Y, hYg, hYp, hYfield, hYMfield⟩ :=
    E6SplitCyclotomicLowerR44.exists_original_lower S D D0 Delta a0 gamma phi
      (lowerPeriod p) f hp ha0 hSD hD0 haS hcomm hdisjoint hgammaL hgammaDelta
      hphiL hphiDelta hgp hgamma2 hphif hperiodGamma hperiodPhi hgen hnoncomm
  let Yirr : Irr H := Irr.ofOrdinary (.ofLinearCharacter Y)
  have hYval (h : H) : Yirr h = (Y h : ℂ) := by
    exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character Y h
  have hXIrr : Representation.IsIrreducible (X.realization.representation.comp S.subtype) := by
    letI := rho.irreducible
    apply MatchedTensorNormal.isIrreducible_of_character_eq rho.representation
      (X.realization.representation.comp S.subtype)
    change rho.character = X.realization.character ∘ S.subtype
    rw [Irr.realization_character]
    exact hXrho.symm
  let j : (S ⊓ H : Subgroup A) →* H := Subgroup.inclusion inf_le_right
  have hYIrr : Representation.IsIrreducible (Yirr.realization.representation.comp j) := by
    let R := OrdinaryIrreducibleCharacter.ofLinearCharacter (Y.comp j)
    letI := R.irreducible
    apply MatchedTensorNormal.isIrreducible_of_character_eq R.representation
      (Yirr.realization.representation.comp j)
    funext x
    change R.character x = Yirr.realization.character (j x)
    rw [Irr.realization_character]
    exact (OrdinaryIrreducibleCharacter.ofLinearCharacter_character (Y.comp j) x).trans
      (hYval (j x)).symm
  have hLower : (originalLower S H Yirr hYIrr).field = lowerField p := by
    change characterField ((Yirr.realization.character) ∘ j) = lowerField p
    rw [Irr.realization_character]
    have hv : (Yirr : H → ℂ) ∘ j = fun x : (S ⊓ H : Subgroup A) => (Y (j x) : ℂ) :=
      funext fun x => hYval (j x)
    rw [hv]
    let swap : (S ⊓ H : Subgroup A) ≃* (H ⊓ S : Subgroup A) :=
      MulEquiv.subgroupCongr (inf_comm S H)
    change characterField ((fun x : (H ⊓ S : Subgroup A) =>
      (Y (Subgroup.inclusion inf_le_left x) : ℂ)) ∘ swap) = lowerField p
    rw [characterField_comp_eq_of_surjective _ swap swap.surjective]
    exact hYMfield
  have hYbound : Yirr.field ≤ lowerField p := by
    change characterField (Yirr : H → ℂ) ≤ lowerField p
    rw [show (Yirr : H → ℂ) = (fun h => (Y h : ℂ)) from funext hYval, hYfield]
  have hdegree : Yirr.degree = 1 := by
    exact Irr.degree_ofOrdinary (.ofLinearCharacter Y)
  exact E6KFixedOriginalInflationR38.exists_original_realization B hB e S H hS
    X Yirr hXIrr hYIrr (lowerField p)
    (hXfield.trans (selected_field_le_lower p f mu heval)) hYbound hLower hdegree
    hA (hSub H) hBA (hBSub (transportedLower B e H)) hcover
    (by simpa only [inf_comm] using hproper) chi hchi

end Feit.E6SplitCyclotomicMatchedR44
