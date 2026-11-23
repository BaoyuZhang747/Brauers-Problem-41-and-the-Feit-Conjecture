import Feit.TrialityRationalBruhatPointsR57
import Feit.TrialityPublishedPinningBorelInputR57
import Feit.TrialityTrivialOriginalMatchedR56

/-! The original prescribed principal triality conclusion on the SAME
source69 adjoint point carrier. The precise MT24.1 coordinates supply the
ordinary Bruhat term locally; the accepted published Tits-section transport
then supplies the original pinned geometry. The existing odd/even principal
construction returns the same character's full-stabilizer realization.
No extra RawInput constructor is exported. The original thirteen character
and auxiliary inputs, actual SL3 embedding and covariance remain explicit.
The prescribed character may be any of the six actual principal labels;
no cusp raw record or proper-series factory is assumed or populated. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj MatrixGroups
namespace Feit.TrialityRationalBruhatPrincipalR57
open Representation CyclicAutomorphismAmbient
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12
open ParabolicLeviProjectionR13 (inflate)
open TrialityOriginalBorelContextR55 (AmbientGeometry)
open TrialityFixedBorelGeometryR55 TrialityLiteralWeylQuotientR57

variable (k : Type) [Field k]
  (AD Nalg : Grp (Over (Spec (CommRingCat.of k))))
  (Falg Fp Gamma : End AD)

local notation "A" => (base k ⟶ AD.X)
local notation "F" => pointEnd k Falg
local notation "sigma" => pointEnd k Fp
local notation "gamma" => pointEnd k Gamma

variable (FN : End Nalg) (iN : Nalg ⟶ AD)
  (hN : FN ≫ iN = iN ≫ Falg)
  (f : ℕ) (hF : ∀ x, (pointEnd k Falg) x = (pointEnd k Gamma) ((pointEnd k Fp)^[f] x))
  (hcomm : Function.Commute (pointEnd k Falg) (pointEnd k Fp)) (hbij : Function.Bijective (pointEnd k Fp))
  [Fintype (fixedPoints k Falg)]
  (g : AmbientGeometry (pointEnd k Falg) (pointEnd k Fp))
  (hNmem : ∀ n : base k ⟶ Nalg.X,
    pointMap k iN n ∈ Subgroup.normalizer (g.T : Set ((base k ⟶ AD.X))))
  {W0 : Type*} (weyl : W0 ≃ Weyl g.T)
  (length0 : W0 → ℕ) (graph0 : Equiv.Perm W0)
  (hlen0 : ∀ w, length0 (graph0 w) = length0 w)
  (tits : W0 → Subgroup.normalizer (g.T : Set ((base k ⟶ AD.X))))
  (hprime0 : ∀ w : W0, (pointEnd k Fp) (Subtype.val (tits w)) = Subtype.val (tits w))
  (hgraph0 : ∀ w : W0,
    (pointEnd k Gamma) (Subtype.val (tits w)) = Subtype.val (tits (graph0 w)))
  (hsection : ∀ w : W0, quotientMap g.T (tits w) = weyl w)
  (rep : {w : W0 // graph0 w = w} → fixedPoints k FN)
  (Ucell : {w : W0 // graph0 w = w} → Subgroup ((base k ⟶ AD.X)))
  (hcell : ∀ w, Ucell w ≤ g.U)
  (hMT : ∀ z : fixedPoints k Falg,
    ∃ w : {w : W0 // graph0 w = w}, ∃ u : Ucell w, ∃ b : g.B,
      (pointEnd k Falg) u.val = u.val ∧ (pointEnd k Falg) b.val = b.val ∧
      z.val = u.val * pointMap k iN (rep w).val * b.val)
  (C : IntermediateField ℚ ℂ) [FiniteDimensional ℚ C]
  (chi : Irr (fixedPoints k Falg))

local notation "S" => fixedPoints k Falg
local notation "phi" => CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij
local notation "P" => fixedPart F g.B
local notation "L" => fixedPart F g.T
local notation "U" => fixedPart F g.U
local notation "hLP" => fixedPart_le F g.hTB
local notation "hUP" => fixedPart_le F g.hUB
local notation "hdis" => fixedPart_disjoint F g.T g.U g.hdis
local notation "hfactor" => fixed_factor F g.B g.T g.U g.hTB g.hUB g.hdis
  g.hfactor g.hFB g.hFT g.hFU

variable
    (hAmbient : BrauerRealisationInput
      (Ambient (CommutingFixedRestrictionR12.automorphism (pointEnd k Falg) (pointEnd k Fp) hcomm hbij)))
    (hBH : ∀ H : Subgroup
      (Ambient (CommutingFixedRestrictionR12.automorphism (pointEnd k Falg) (pointEnd k Fp) hcomm hbij)),
      BrauerRealisationInput H)
    (principalSeries : Set (Irr (fixedPoints k Falg)))
    (principalLabels : Fin 6 ≃ principalSeries)
    (hfield : ∀ i, (principalLabels i).val.field = ⊥)
    (hocc : ∀ i, Feit.characterInnerProduct
      (Representation.ind ((fixedPart (pointEnd k Falg) g.B)).subtype
        (inflate (fixedPart (pointEnd k Falg) g.B) (fixedPart (pointEnd k Falg) g.T) (fixedPart (pointEnd k Falg) g.U) (fixedPart_le (pointEnd k Falg) g.hTB) (fixedPart_le (pointEnd k Falg) g.hUB) (fixedPart_disjoint (pointEnd k Falg) g.T g.U g.hdis) (fixed_factor (pointEnd k Falg) g.B g.T g.U g.hTB g.hUB g.hdis g.hfactor g.hFB g.hFT g.hFU)
          (Representation.trivial ℂ (fixedPart (pointEnd k Falg) g.T) (Fin 1 → ℂ)))).character
      ((principalLabels i).val : (fixedPoints k Falg) → ℂ) ≠ 0)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition
      (CommutingFixedRestrictionR12.automorphism (pointEnd k Falg) (pointEnd k Fp) hcomm hbij) (3 * f))
    (unipotentSeries : Set (Irr (fixedPoints k Falg)))
    (labels : (Fin 6 ⊕ Fin 2) ≃ unipotentSeries)
    (principal_agrees : ∀ i, (principalLabels i).val = (labels (Sum.inl i)).val)
    (hchi : chi ∈ unipotentSeries)
    (hC : C ≤ cyclotomicClosure) (hI : Complex.I ∈ C)

/- Odd characteristic: the SAME prescribed member of the six principal
constituents and the actual fixed SL3 order-four element. -/
include hN hNmem hF hcomm hbij hlen0 hprime0 hgraph0 hsection hcell hMT
  hAmbient hBH hfield hocc recognition principal_agrees hchi hC hI in
theorem odd_principal_matched
    (hprincipal : chi ∈ principalSeries) {k0 : Type*} [Field k0]
    (iota : SL(3, k0) →* S) (hiota : Function.Injective iota)
    (sigma0 : k0 ≃+* k0)
    (he : ∀ M, (phi) (iota M) = iota (Matrix.SpecialLinearGroup.map sigma0.toRingHom M))
    (hodd : (2 : k0) ≠ 0) :
    Nonempty (CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi)) := by
  let j : Fin 6 := principalLabels.symm ⟨chi, hprincipal⟩
  have hj : (principalLabels j).val = chi :=
    congrArg Subtype.val (principalLabels.apply_symm_apply ⟨chi, hprincipal⟩)
  have hfieldChi : chi.field = ⊥ := by
    rw [← hj]
    exact hfield j
  have hoccChi : Feit.characterInnerProduct
      (Representation.ind (P).subtype
        (inflate P L U hLP hUP hdis hfactor
          (Representation.trivial ℂ L (Fin 1 → ℂ)))).character
      (chi : S → ℂ) ≠ 0 := by
    rw [← hj]
    exact hocc j
  let raw := TrialityPublishedPinningBorelInputR57.original_input
    F sigma gamma f hF hcomm hbij g weyl length0 graph0 hlen0
    tits hprime0 hgraph0 C chi hsection
    (TrialityRationalBruhatPointsR57.ordinary_bruhat
      k AD Nalg Falg Fp FN iN hN g hNmem graph0 rep Ucell hcell hMT)
    hAmbient hBH principalSeries principalLabels hfield hocc recognition
    unipotentSeries labels principal_agrees hchi hC hI
  obtain ⟨V⟩ := TrialityTrivialOriginalMatchedR56.original_odd_principal
    raw.D F sigma gamma f raw.hF raw.hcomm raw.hbij raw.lift raw.hprime raw.hgraph
    P L U hLP hUP hdis hfactor
    (fixedPart_stable F sigma raw.hcomm raw.hbij g.B g.hB)
    (fixedPart_stable F sigma raw.hcomm raw.hbij g.T g.hT)
    (fixedPart_stable F sigma raw.hcomm raw.hbij g.U g.hU)
    raw.hBruhat raw.hAmbient raw.hBH chi hfieldChi hoccChi raw.recognition
    iota hiota sigma0 he hodd
  exact ⟨V.realization⟩

/- Characteristic two: the SAME prescribed principal constituent and
actual SL3 unipotent, with the same full character stabilizer. -/
include hN hNmem hF hcomm hbij hlen0 hprime0 hgraph0 hsection hcell hMT
  hAmbient hBH hfield hocc recognition principal_agrees hchi hC hI in
theorem even_principal_matched
    (hprincipal : chi ∈ principalSeries) {k0 : Type*} [Field k0] [CharP k0 2]
    (iota : SL(3, k0) →* S) (hiota : Function.Injective iota)
    (sigma0 : k0 ≃+* k0)
    (he : ∀ M, (phi) (iota M) = iota (Matrix.SpecialLinearGroup.map sigma0.toRingHom M)) :
    Nonempty (CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi)) := by
  let j : Fin 6 := principalLabels.symm ⟨chi, hprincipal⟩
  have hj : (principalLabels j).val = chi :=
    congrArg Subtype.val (principalLabels.apply_symm_apply ⟨chi, hprincipal⟩)
  have hfieldChi : chi.field = ⊥ := by
    rw [← hj]
    exact hfield j
  have hoccChi : Feit.characterInnerProduct
      (Representation.ind (P).subtype
        (inflate P L U hLP hUP hdis hfactor
          (Representation.trivial ℂ L (Fin 1 → ℂ)))).character
      (chi : S → ℂ) ≠ 0 := by
    rw [← hj]
    exact hocc j
  let raw := TrialityPublishedPinningBorelInputR57.original_input
    F sigma gamma f hF hcomm hbij g weyl length0 graph0 hlen0
    tits hprime0 hgraph0 C chi hsection
    (TrialityRationalBruhatPointsR57.ordinary_bruhat
      k AD Nalg Falg Fp FN iN hN g hNmem graph0 rep Ucell hcell hMT)
    hAmbient hBH principalSeries principalLabels hfield hocc recognition
    unipotentSeries labels principal_agrees hchi hC hI
  obtain ⟨V⟩ := TrialityTrivialOriginalMatchedR56.original_even_principal
    raw.D F sigma gamma f raw.hF raw.hcomm raw.hbij raw.lift raw.hprime raw.hgraph
    P L U hLP hUP hdis hfactor
    (fixedPart_stable F sigma raw.hcomm raw.hbij g.B g.hB)
    (fixedPart_stable F sigma raw.hcomm raw.hbij g.T g.hT)
    (fixedPart_stable F sigma raw.hcomm raw.hbij g.U g.hU)
    raw.hBruhat raw.hAmbient raw.hBH chi hfieldChi hoccChi raw.recognition
    iota hiota sigma0 he
  exact ⟨V.realization⟩

end Feit.TrialityRationalBruhatPrincipalR57
