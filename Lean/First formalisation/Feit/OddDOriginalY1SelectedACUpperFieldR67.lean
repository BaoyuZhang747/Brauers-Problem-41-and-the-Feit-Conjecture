import Feit.OddDOriginalY1SelectedACSeparationR67
import Feit.OddDOriginalY1FourFixedPacketR67
import Feit.OddDOriginalProjectorSmallFieldR54

/-! Original A/C upper-field application for the GIVEN chi and SAME beta.
The accepted selected-class separation and finite CF4 values combine with
the original CF4-fixed equal-cusp packet theorem. Only the precise canonical
and regular-dual dictionary is added, attached to the SAME G/N/rho.
No packet, field, separation or projector outcome is a public input.
This proves upper containment only: exact field equality, complete original
model applicability, Case B and actor/cover conclusions remain separate. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators commutatorElement
open Polynomial
namespace Feit.OddDOriginalY1SelectedACUpperFieldR67
open SelectorStabilizerGeometryR2 IsotypicStabilizerTraceR2
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59
open OddDOriginalSpinRadicalThetaR58 OddDOriginalSpinRadicalProperR58
open OddDOriginalFixedVolumeCentreR59 OddDOriginalFixedVolumeProjectorR59
open OddDOriginalEquivariantSpinEmbeddingR59 OddDOriginalFixedVolumeLowerR59
open OddDOriginalSubgroupProjectorTransportR65 CenteredJordanSumR2
open OddDOriginalOrthogonalOddChainsR58 AllCharacteristicCayleyR2 FiniteFieldFixedMatricesR3
open SourceSelectorCoverR2

open OddDOriginalProjectorSeparationR54

private theorem same_beta_projector_value
    {N : Type} [Group N] [Finite N]
    (chi : Irr N) (U : Subgroup N) (theta : Irr U)
    (beta : Irr (originalLower U theta))
    (hirr : Representation.IsIrreducible
      (betaRepresentation chi.realization.representation U theta))
    (hdegree : theta.degree = 1)
    (hbetaTrace : ∀ m, beta m =
      (betaRepresentation chi.realization.representation U theta).character m)
    (m : originalLower U theta) :
    beta.closureValue m = projectorValue U theta chi m.val := by
  letI : Fintype U := Fintype.ofFinite U
  letI : Representation.IsIrreducible
      (betaRepresentation chi.realization.representation U theta) := hirr
  have htrace : beta m = (Nat.card U : ℂ)⁻¹ *
      ∑ u : U, theta u⁻¹ * chi (m.val * u) :=
    (hbetaTrace m).trans
      ((GradedSelectorCharacterR2.beta_apply chi.realization.representation U theta m).symm.trans
        ((GradedSelectorCharacterR2.character_formula
          chi.realization.representation U theta hdegree m).trans
          (congrArg (fun c : N → ℂ => (Nat.card U : ℂ)⁻¹ *
            ∑ u : U, theta u⁻¹ * c (m.val * u)) chi.realization_character)))
  have hnat (k : ℕ) : ((k : cyclotomicClosure) : ℂ) = (k : ℂ) :=
    map_natCast cyclotomicClosure.subtype k
  apply Subtype.ext
  simpa only [projectorValue, IntermediateField.coe_mul, IntermediateField.coe_inv,
    IntermediateField.coe_sum, hnat, Irr.closureValue_coe] using htrace

private def fourAnchor : cyclotomicField 4 → cyclotomicClosure :=
  IntermediateField.inclusion (cyclotomicField_le_closure (by decide : 0 < 4))

private theorem four_anchor_mem
    (K : IntermediateField ℚ ℂ) (hfourK : cyclotomicField 4 ≤ K)
    (c : cyclotomicField 4) : (fourAnchor c : ℂ) ∈ K := by
  have hcoe : (fourAnchor c : ℂ) = (c : ℂ) :=
    IntermediateField.coe_inclusion
      (cyclotomicField_le_closure (by decide : 0 < 4)) c
  exact hcoe.symm ▸ hfourK c.property

private theorem four_fixed_of_anchor_fixed
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ha : ∀ c, sigma (fourAnchor c) = fourAnchor c) :
    ∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField 4 → sigma z = z := by
  intro z hz
  let c : cyclotomicField 4 := ⟨(z : ℂ), hz⟩
  have hc : fourAnchor c = z := by apply Subtype.ext; rfl
  exact (congrArg sigma hc).symm.trans ((ha c).trans hc)

private theorem upper_field_finiteDimensional (p : ℕ) [Fact p.Prime] :
    FiniteDimensional ℚ (cyclotomicField p ⊔ cyclotomicField 4 : IntermediateField ℚ ℂ) := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  letI : FiniteDimensional ℚ (cyclotomicField p) := cyclotomicField_finiteDimensional p
  letI : FiniteDimensional ℚ (cyclotomicField 4) := cyclotomicField_finiteDimensional 4
  exact IntermediateField.finiteDimensional_sup (cyclotomicField p) (cyclotomicField 4)

private theorem same_finite_image_values
    {N B : Type} [Group N] [Finite N] [Group B]
    (chi : Irr N) (U : Subgroup N) (theta : Irr U) (p : ℕ)
    (beta : Irr (originalLower U theta)) (f : B →* originalLower U theta)
    (hformula : ∀ m : originalLower U theta,
      beta.closureValue m = projectorValue U theta chi m.val)
    (hvalues : ∀ b, beta (f b) ∈ cyclotomicField 4) :
    ∀ b : f.range, (projectorValue U theta chi b.val.val : ℂ) ∈
      (cyclotomicField p ⊔ cyclotomicField 4 : IntermediateField ℚ ℂ) := by
  intro b
  obtain ⟨a, ha⟩ := b.property
  rw [← hformula, Irr.closureValue_coe, ← ha]
  exact (show cyclotomicField 4 ≤ cyclotomicField p ⊔ cyclotomicField 4
    from le_sup_right) (hvalues a)

private theorem packet_of_four_anchor_fixed
    {N : Type} [Group N] [Finite N]
    (chi : Irr N) (U : Subgroup N) (theta : Irr U)
    (hBrauerN : BrauerRealisationInput N) (packet : Set (Irr N))
    (hpacketFour : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField 4 → sigma z = z) →
      Irr.galoisConjugate hBrauerN sigma chi ∈ packet) :
    ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ u, sigma (theta.closureValue u) = theta.closureValue u) →
      (∀ c, sigma (fourAnchor c) = fourAnchor c) →
      Irr.galoisConjugate hBrauerN sigma chi ∈ packet := by
  intro sigma _ ha
  exact hpacketFour sigma (four_fixed_of_anchor_fixed sigma ha)

private theorem same_image_range_separation
    {N B : Type} [Group N] [Finite N] [Group B]
    (chi : Irr N) (U : Subgroup N) (theta : Irr U)
    (packet : Set (Irr N)) (f : B →* originalLower U theta)
    (hseparate : ∀ tau : Irr N, tau ∈ packet →
      (∀ b, projectorValue U theta tau (f b).val =
        projectorValue U theta chi (f b).val) → tau = chi) :
    ∀ tau ∈ packet,
      (∀ b : f.range, projectorValue U theta tau b.val.val =
        projectorValue U theta chi b.val.val) → tau = chi := by
  intro tau htau hv
  apply hseparate tau htau
  intro b
  exact hv ⟨f b, ⟨b, rfl⟩⟩

private theorem character_field_le_of_same_four_fixed_image
    {N B : Type} [Group N] [Finite N] [Group B]
    (chi : Irr N) (U : Subgroup N) (theta : Irr U)
    (hBrauerN : BrauerRealisationInput N) (packet : Set (Irr N))
    (f : B →* originalLower U theta)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) (hthetaK : theta.field ≤ K)
    (hfourK : cyclotomicField 4 ≤ K)
    (hvaluesK : ∀ b : f.range, (projectorValue U theta chi b.val.val : ℂ) ∈ K)
    (hseparate : ∀ tau : Irr N, tau ∈ packet →
      (∀ b, projectorValue U theta tau (f b).val =
        projectorValue U theta chi (f b).val) → tau = chi)
    (hpacketFour : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField 4 → sigma z = z) →
      Irr.galoisConjugate hBrauerN sigma chi ∈ packet) :
    chi.field ≤ K := by
  exact OddDOriginalProjectorSmallFieldR54.original_field_le_of_finite_values
    U theta chi hBrauerN fourAnchor packet
    (packet_of_four_anchor_fixed chi U theta hBrauerN packet hpacketFour)
    f.range (same_image_range_separation chi U theta packet f hseparate)
    K hK hthetaK (four_anchor_mem K hfourK) hvaluesK

private theorem same_finite_image_character_upper_field
    {N B : Type} [Group N] [Finite N] [Group B]
    (chi : Irr N) (U : Subgroup N) (theta : Irr U)
    (hBrauerN : BrauerRealisationInput N) (packet : Set (Irr N))
    (p : ℕ) [Fact p.Prime] (f : B →* originalLower U theta)
    (hfield : theta.field = cyclotomicField p)
    (hvaluesK : ∀ b : f.range, (projectorValue U theta chi b.val.val : ℂ) ∈
      (cyclotomicField p ⊔ cyclotomicField 4 : IntermediateField ℚ ℂ))
    (hseparate : ∀ tau : Irr N, tau ∈ packet →
      (∀ b, projectorValue U theta tau (f b).val =
        projectorValue U theta chi (f b).val) → tau = chi)
    (hpacketFour : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField 4 → sigma z = z) →
      Irr.galoisConjugate hBrauerN sigma chi ∈ packet) :
    chi.field ≤ cyclotomicField p ⊔ cyclotomicField 4 := by
  let K : IntermediateField ℚ ℂ := cyclotomicField p ⊔ cyclotomicField 4
  letI : FiniteDimensional ℚ K := upper_field_finiteDimensional p
  have hK : K ≤ cyclotomicClosure := sup_le
    (cyclotomicField_le_closure (Fact.out : p.Prime).pos)
    (cyclotomicField_le_closure (by decide : 0 < 4))
  have hthetaK : theta.field ≤ K := by rw [hfield]; exact le_sup_left
  exact character_field_le_of_same_four_fixed_image chi U theta hBrauerN packet f
    K hK hthetaK le_sup_right hvaluesK hseparate hpacketFour

private theorem same_finite_image_upper_field
    {N B : Type} [Group N] [Finite N] [Group B]
    (chi : Irr N) (U : Subgroup N) (theta : Irr U)
    (hBrauerN : BrauerRealisationInput N) (packet : Set (Irr N))
    (p : ℕ) [Fact p.Prime]
    (beta : Irr (originalLower U theta))
    (f : B →* originalLower U theta)
    (hfield : theta.field = cyclotomicField p)
    (hformula : ∀ m : originalLower U theta,
      beta.closureValue m = projectorValue U theta chi m.val)
    (hupper : beta.field ≤ chi.field ⊔ cyclotomicField p)
    (hvalues : ∀ b, beta (f b) ∈ cyclotomicField 4)
    (hseparate : ∀ tau : Irr N, tau ∈ packet →
      (∀ b, projectorValue U theta tau (f b).val =
        projectorValue U theta chi (f b).val) → tau = chi)
    (hpacketFour : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField 4 → sigma z = z) →
      Irr.galoisConjugate hBrauerN sigma chi ∈ packet) :
    chi.field ≤ cyclotomicField p ⊔ cyclotomicField 4 ∧
      beta.field ≤ cyclotomicField p ⊔ cyclotomicField 4 := by
  have hchiK := same_finite_image_character_upper_field chi U theta hBrauerN packet p f
    hfield (same_finite_image_values chi U theta p beta f hformula hvalues)
    hseparate hpacketFour
  exact ⟨hchiK, hupper.trans (sup_le hchiK le_sup_left)⟩

variable {G : Type} [Group G] [Finite G]

local instance : Finite (ConjClasses G) :=
  Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective

variable (rho : Irr G) (O : Set (ConjClasses G))
  (r : O → G) (hr : ∀ c, ConjClasses.mk (r c) = c.val)
  (s : ℕ) (Ac : O → Type) [∀ c, Group (Ac c)]
  (pc : ∀ c, Multiplicative (evenSigns s) →* Ac c)
  (Fc : ∀ c, Ac c →* Ac c)
  (hc : ∀ c, OriginalComponentInput (pc c) (Fc c))
  (c0 : O) (Drho : ℚ[X]) (Gamma : O → G → ℂ) (Y : O → ℂ)

local instance : Fintype O := Fintype.ofFinite O

variable
  (hTaylor : characterInnerProduct
    (fun g => ∑ c : O, (((Fc c).eqLocus (MonoidHom.id (Ac c))).index : ℂ) *
      star (Y c) * Gamma c g) rho =
        (Nat.card (Ac c0) : ℂ) / (Drho.trailingCoeff.den : ℂ))
  (hY : ∀ c, Y c = 1)
  (U : O → Subgroup G) (theta : ∀ c, Irr (U c))
  (ell : ∀ c, U c →* ℂˣ) (hTheta : ∀ c u, theta c u = (ell c u : ℂ))
  (opp : O ≃ O)
  (hGGGR : ∀ c, Gamma (opp c) = inducedCharacterFunction (U c) (theta c))

include hr hc hTaylor hY hTheta hGGGR in
/-- Original SAME-selected Case A field upper bounds for GIVEN chi and retained beta. -/
theorem same_selected_case_A_upper_field (hs : 2 ≤ s)
    {Dcusp DA OG OH Ocusp : ℚ[X]} {g h c num den : List (ℕ × ℚ)} {a : ℕ}
    (hCusp : OriginalCuspInput s 2 Dcusp Ocusp c)
    (hHook : OriginalHookInput DA a num den) (hg : ValidFactors g) (hh : ValidFactors h)
    (hOG : OG = unitProduct g) (hOH : OH = unitProduct h)
    (hJordan : Drho * OH = OG * Dcusp * DA)
    (N : Subgroup G) [N.Normal] (hUN : ∀ c, U c ≤ N)
    (chi : Irr N) (hchi : Irr.LiesAbove N.subtype chi rho) :
  let selected := OddDOriginalY1CaseBSaturationR66.supportedClass
    (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
    (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
    (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
    (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
    (opp := opp) (hGGGR := hGGGR)
    (hs := hs) (hCusp := hCusp) (hHook := hHook) (hg := hg) (hh := hh)
    (hOG := hOG) (hOH := hOH) (hJordan := hJordan);
  let Uin : Subgroup N := (U selected.val).subgroupOf N;
  let thetaN : Irr Uin := thetaInSubgroup N (U selected.val) (hUN selected.val)
    (theta selected.val);
  ∀ {H T : Type} [Group H] [CommGroup T]
  (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
  (FZ : Subgroup.center H →* Subgroup.center H)
  (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
  (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z))
  (model : G ≃* (quotientFrobenius j FH FT FZ hFZ hjF).eqLocus
    (MonoidHom.id ((H × T) ⧸ OddDOriginalDiagonalQuotientR57.diagonalKernel j)))
  (hN : N = (rationalSpin j FH FT FZ hFZ hjF).range.comap model.toMonoidHom)
  (Ubar : Subgroup H)
  (hU : (Subgroup.subgroupOf (U selected.val) N) = (originalU FH Ubar).map (spinIntoN j FH FT FZ hFZ hjF N model hN))
  (Pbar EH : Subgroup H) (hEP : EH ≤ Pbar)
  [hRadicalNormal : (Ubar.subgroupOf Pbar).Normal]
  {S Fq K : Type*} [Fintype S] [DecidableEq S]
  [Field Fq] [Finite Fq] [Field K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K]
  (lengths : S → ℕ) (coeff : S → Fq)
  (hcoeff : ∀ v, coeff v ≠ 0) (hodd : ∀ v, Odd (lengths v))
  (piK : H →* (ChainMatrix (F := K) lengths)ˣ)
  (piF : fixedSpin FH →* (ChainMatrix (F := Fq) lengths)ˣ)
  (rootCount : ℕ) (x : Fin rootCount → K → H)
  (y : Fin rootCount → K → (ChainMatrix (F := K) lengths)ˣ)
  (scale : Fin rootCount → K)
  (hroot : OriginalRootInput lengths coeff hcoeff hodd FH Pbar Ubar piK piF rootCount x y scale)
  (hj : Function.Injective j)
  (p : ℕ) [Fact p.Prime] [CharP Fq p] [Algebra (ZMod p) Fq]
  (psi : AddChar (ZMod p) ℂ) (htwo : (2 : Fq) ≠ 0)
  (Xmatrix : ChainMatrix (F := Fq) lengths)
  (hcentral : ∀ b ∈ EH,
    (piK b).val * Xmatrix.map (algebraMap Fq K) * ((piK b)⁻¹).val =
      Xmatrix.map (algebraMap Fq K))
  (hformula : ∀ u : originalU FH Ubar,
    (thetaInSubgroup N (U selected.val) (hUN selected.val) (theta selected.val)) (baseRadicalMap j FH FT FZ hFZ hjF N model hN (Subgroup.subgroupOf (U selected.val) N) Ubar hU u) =
      psi (Algebra.trace (ZMod p) Fq (Matrix.trace
        (Xmatrix * cayley (2 : Fq)⁻¹ (2 : Fq)⁻¹ (piF u.val).val))))
  {A : Type} [Group A]
  (zH : Subgroup.center H) (minusOne : Subgroup.center A)
  (volumeH : (Fin (2*s) → ZMod 2) → H)
  (cliff : H →* A) (generator : Fin (2*s) → A)
  (FA : A →* A) (delta : Fin (2*s) → ZMod 2)
  (hVolume : OddDOriginalVolumeRelationsR59.OriginalVolumeInput
    zH minusOne volumeH cliff generator FH FA delta)
  (hSigned : OriginalSignedInput zH EH volumeH)
  (hzH : zH*zH=1) (hz : (zH : H) ≠ 1)
  (hnegative : (scalarCharacter zH minusOne volumeH cliff generator FH FA delta hVolume EH hSigned
    j FT FZ hFZ hjF model rho
    (scalarGenerator zH minusOne volumeH cliff generator FH FA delta hVolume EH hSigned) : ℂ) = -1)
  [hPerfect : Group.IsPerfect N] [hSimple : IsSimpleGroup (N ⧸ Subgroup.center N)]
  (hcentre : OriginalFiniteCentreInput p FH) (hpsi : psi ≠ 1)
  (n : ℕ) (hn : 5 ≤ n) (hChainDimension : ∑ v, lengths v = 2*n)
  (hBlockMultiplicity : ∀ d, (Finset.univ.filter (fun v => lengths v = d)).card ≤ 2)
  (hX : Xmatrix = shiftOperator lengths Fq)
  (blockEnum : Fin (2*s) ≃ S)
  (hSquares : ∀ i, generator i ^ 2 = (minusOne : A) ^ ((lengths (blockEnum i) - 1) / 2))
  (caseSign : ZMod 2) (hCase : delta = fun _ => caseSign)
  {ct_D ct_Dtilde : Type*} [Group ct_D] [Group ct_Dtilde]
  (ct_Ftilde : ct_Dtilde →* ct_Dtilde) (ct_q : ct_Dtilde →* ct_D)
  (ct_s : ct_D) (ct_hs4 : ct_s ^ 4 = 1)
  (ct_sTilde : ct_Dtilde) (ct_hqs : ct_q ct_sTilde = ct_s) (ct_hFsTilde : ct_Ftilde ct_sTilde = ct_sTilde)
  (ct_R : Subgroup ct_Dtilde) (ct_hR : ∀ x, x ∈ ct_R ↔ ct_Ftilde x = x)
  {ct_O ct_J ct_HO ct_HJ : Type*} [Group ct_HO] [Group ct_HJ]
  (ct_orthogonal : ct_O → Irr ct_HO) (ct_typeA : ct_J → Irr ct_HJ)
  (ct_hOrthogonal : Function.Injective ct_orthogonal) (ct_hTypeA : Function.Injective ct_typeA)
  (ct_cusp : ct_O) (ct_staircase : ct_J)
  (ct_hCuspRat : ∀ x, ∃ a : ℚ, ct_orthogonal ct_cusp x = (a : ℂ))
  (ct_hStaircaseRat : ∀ x, ∃ a : ℚ, ct_typeA ct_staircase x = (a : ℂ))
  (ct_coefficientO : (ℂ ≃ₐ[ℚ] ℂ) → ct_O → ct_O)
  (ct_coefficientJ : (ℂ ≃ₐ[ℚ] ℂ) → ct_J → ct_J)
  (ct_coefficientTuple : (ℂ ≃ₐ[ℚ] ℂ) → ct_O × ct_O × ct_J → ct_O × ct_O × ct_J)
  (ct_hCoefficientO : ∀ t v x, ct_orthogonal (ct_coefficientO t v) x = t (ct_orthogonal v x))
  (ct_hCoefficientJ : ∀ t j x, ct_typeA (ct_coefficientJ t j) x = t (ct_typeA j x))
  (ct_hCoefficientTuple : ∀ t (v w : ct_O) (j : ct_J),
    ct_coefficientTuple t (v, w, j) = (ct_coefficientO t v, ct_coefficientO t w, ct_coefficientJ t j))
  (ct_lineEquiv : ↥(ct_q.ker ⊓ ct_R) ≃* (G ⧸ N →* ℂˣ))
  (ct_character : ct_Dtilde → ct_O × ct_O × ct_J → Irr G)
  (ct_hG : BrauerRealisationInput G) (ct_hN : BrauerRealisationInput N)
  (ct_hcomplex : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
    ∃ tau : ℂ ≃ₐ[ℚ] ℂ,
      ∀ z : cyclotomicClosure, (sigma z : ℂ) = tau (z : ℂ))
  (ct_hSV : ∀ (sigma0 : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (tau0 : ℂ ≃ₐ[ℚ] ℂ) (r : ℕ),
    (∀ z : cyclotomicClosure, (sigma0 z : ℂ) = tau0 (z : ℂ)) →
    Nat.Coprime r (Monoid.exponent G) →
    (∀ z : cyclotomicClosure, z ^ Monoid.exponent G = 1 → sigma0 z = z ^ r) →
    ∀ label, Irr.galoisConjugate ct_hG sigma0 (ct_character ct_sTilde label) =
      ct_character (ct_sTilde ^ r) (ct_coefficientTuple tau0 label))
  (ct_hCentral : ∀ z : ↥(ct_q.ker ⊓ ct_R), ∀ label,
    ct_character (ct_sTilde * z) label =
      (ct_character ct_sTilde label).twist ((ct_lineEquiv z).comp (QuotientGroup.mk' N)))
  (ct_hrho : rho = ct_character ct_sTilde (ct_cusp, ct_cusp, ct_staircase)),
  ∃ xi : Irr N, ∃ g : G,
    Irr.LiesAbove N.subtype xi rho ∧ Irr.LiesAbove Uin.subtype thetaN xi ∧
    Irr.automorphism (MulAut.conjNormal g) xi = chi ∧
    0 < Module.finrank ℂ (space chi.realization.representation
      (Uin.map (MulAut.conjNormal g).toMonoidHom)
      (VirtualFiberProduct.pullbackIrr
        ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)) ∧
    ∃ eM : originalLower Uin thetaN ≃*
        originalLower (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN),
      (∀ m, (eM m).val = (MulAut.conjNormal g) m.val) ∧
      (∀ m, (betaRepresentation xi.realization.representation Uin thetaN).character m =
        (betaRepresentation chi.realization.representation
          (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)).character
          (eM m)) ∧
      Module.finrank ℂ (space xi.realization.representation Uin thetaN) =
        Module.finrank ℂ (space chi.realization.representation
          (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)) ∧
      Representation.IsIrreducible (betaRepresentation chi.realization.representation
        (Uin.map (MulAut.conjNormal g).toMonoidHom)
        (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)) ∧
      ∃ beta : Irr (originalLower (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)),
        originalLower (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN) < ⊤ ∧
        (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN).degree = 1 ∧
        (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN).field = cyclotomicField p ∧
        (∀ m, beta m = (betaRepresentation chi.realization.representation
          (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)).character m) ∧
        beta.degree = 2^(s-1) ∧
        characterInnerProduct (beta : originalLower (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN) → ℂ)
          (fun m => chi m.val) = 1 ∧
        cyclotomicField p ≤ beta.field ∧ beta.field ≤ chi.field ⊔ cyclotomicField p ∧
        let iE0 := lowerInclusion j FH FT FZ hFZ hjF N model hN Uin Ubar hU Pbar EH hEP
          lengths coeff hcoeff hodd piK piF rootCount x y scale hroot hj p psi htwo
          thetaN Xmatrix hcentral hformula;
        (∀ b : originalFixed EH FH,
          (eM (iE0 b)).val = (MulAut.conjNormal g)
            (spinIntoN j FH FT FZ hFZ hjF N model hN b.val)) ∧
        (∀ b : originalFixed EH FH, beta (eM (iE0 b)) ∈ cyclotomicField 4) ∧
        (∀ tau : Irr N, Irr.LiesAbove N.subtype tau rho →
          (∀ b : originalFixed EH FH,
            projectorValue (Uin.map (MulAut.conjNormal g).toMonoidHom)
              (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)
              tau (eM (iE0 b)).val =
            projectorValue (Uin.map (MulAut.conjNormal g).toMonoidHom)
              (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)
              chi (eM (iE0 b)).val) → tau = chi) ∧
        chi.field ≤ cyclotomicField p ⊔ cyclotomicField 4 ∧
        beta.field ≤ cyclotomicField p ⊔ cyclotomicField 4 := by
  intro selected Uin thetaN
  intro H T _ _ j FH FT FZ hFZ hjF model hN
  intro Ubar hU Pbar EH hEP hRadicalNormal S Fq K _ _ _
  intro _ _ _ _ lengths coeff hcoeff hodd piK piF rootCount x
  intro y scale hroot hj p _ _ _ psi htwo Xmatrix hcentral
  intro hformula A _ zH minusOne volumeH cliff generator FA delta hVolume hSigned
  intro hzH hz hnegative hPerfect hSimple hcentre hpsi n hn hChainDimension hBlockMultiplicity hX
  intro blockEnum hSquares caseSign hCase
  intro ct_D ct_Dtilde _ _ ct_Ftilde ct_q ct_s ct_hs4 ct_sTilde ct_hqs ct_hFsTilde ct_R ct_hR
  intro ct_O ct_J ct_HO ct_HJ _ _ ct_orthogonal ct_typeA ct_hOrthogonal ct_hTypeA
  intro ct_cusp ct_staircase ct_hCuspRat ct_hStaircaseRat ct_coefficientO ct_coefficientJ
  intro ct_coefficientTuple ct_hCoefficientO ct_hCoefficientJ ct_hCoefficientTuple
  intro ct_lineEquiv ct_character ct_hG ct_hN ct_hcomplex ct_hSV ct_hCentral ct_hrho
  obtain ⟨xi, g0, hxi, htheta, hgxi, hpos, eM, hval, htrace, hdim, hirr,
      beta, hproper, hthetaDegree, hthetaField, hbetaTrace, hbetaDegree, hmult, hlower, hupper,
      himage, hvalues, hseparate⟩ :=
    OddDOriginalY1SelectedACSeparationR67.same_selected_case_A_separation
      (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
      (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
      (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
      (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
      (opp := opp) (hGGGR := hGGGR)
      (hs := hs) (hCusp := hCusp) (hHook := hHook) (hg := hg) (hh := hh)
      (hOG := hOG) (hOH := hOH) (hJordan := hJordan)
      (N := N) (hUN := hUN) (chi := chi) (hchi := hchi)
      j FH FT FZ hFZ hjF model hN Ubar hU Pbar EH hEP
      lengths coeff hcoeff hodd piK piF rootCount x y scale hroot hj p psi htwo
      Xmatrix hcentral hformula zH minusOne volumeH cliff generator FA delta hVolume hSigned
      hzH hz hnegative hcentre hpsi n hn hChainDimension hBlockMultiplicity hX blockEnum hSquares caseSign hCase
  have hpacketFour : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField 4 → sigma z = z) →
      Irr.LiesAbove N.subtype (Irr.galoisConjugate ct_hN sigma chi) rho := by
    intro sigma hfour
    obtain ⟨_, _, _, _, _, _, _, _, hpacket⟩ :=
      OddDOriginalY1FourFixedPacketR67.original_four_fixed_packet
        N ct_Ftilde ct_q ct_s ct_hs4 ct_sTilde ct_hqs ct_hFsTilde ct_R ct_hR
        ct_orthogonal ct_typeA ct_hOrthogonal ct_hTypeA ct_cusp ct_staircase
        ct_hCuspRat ct_hStaircaseRat ct_coefficientO ct_coefficientJ ct_coefficientTuple
        ct_hCoefficientO ct_hCoefficientJ ct_hCoefficientTuple ct_lineEquiv ct_character
        ct_hG ct_hN ct_hcomplex ct_hSV ct_hCentral rho ct_hrho sigma hfour
    exact (hpacket chi).mpr hchi
  refine ⟨xi, g0, hxi, htheta, hgxi, hpos, eM, hval, htrace, hdim, hirr,
    beta, hproper, hthetaDegree, hthetaField, hbetaTrace, hbetaDegree, hmult, hlower, hupper, ?_⟩
  let iE0 := lowerInclusion j FH FT FZ hFZ hjF N model hN Uin Ubar hU Pbar EH hEP
          lengths coeff hcoeff hodd piK piF rootCount x y scale hroot hj p psi htwo
          thetaN Xmatrix hcentral hformula
  have hfields := same_finite_image_upper_field chi
    (Uin.map (MulAut.conjNormal g0).toMonoidHom)
    (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g0).subgroupMap Uin).symm thetaN)
    ct_hN {tau | Irr.LiesAbove N.subtype tau rho} p beta
    (eM.toMonoidHom.comp iE0) hthetaField
    (same_beta_projector_value chi
      (Uin.map (MulAut.conjNormal g0).toMonoidHom)
      (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g0).subgroupMap Uin).symm thetaN)
      beta hirr hthetaDegree hbetaTrace)
    hupper hvalues hseparate hpacketFour
  exact ⟨himage, hvalues, hseparate, hfields.1, hfields.2⟩


include hr hc hTaylor hY hTheta hGGGR in
/-- Original SAME-selected Case C field upper bounds for GIVEN chi and retained beta. -/
theorem same_selected_case_C_upper_field (hs : 2 ≤ s)
    {Dcusp DA OG OH Ocusp : ℚ[X]} {g h c num den : List (ℕ × ℚ)} {a : ℕ}
    (hCusp : OriginalCuspInput s 2 Dcusp Ocusp c)
    (hHook : OriginalHookInput DA a num den) (hg : ValidFactors g) (hh : ValidFactors h)
    (hOG : OG = unitProduct g) (hOH : OH = unitProduct h)
    (hJordan : Drho * OH = OG * Dcusp * DA)
    (N : Subgroup G) [N.Normal] (hUN : ∀ c, U c ≤ N)
    (chi : Irr N) (hchi : Irr.LiesAbove N.subtype chi rho) :
  let selected := OddDOriginalY1CaseBSaturationR66.supportedClass
    (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
    (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
    (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
    (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
    (opp := opp) (hGGGR := hGGGR)
    (hs := hs) (hCusp := hCusp) (hHook := hHook) (hg := hg) (hh := hh)
    (hOG := hOG) (hOH := hOH) (hJordan := hJordan);
  let Uin : Subgroup N := (U selected.val).subgroupOf N;
  let thetaN : Irr Uin := thetaInSubgroup N (U selected.val) (hUN selected.val)
    (theta selected.val);
  ∀ {H T : Type} [Group H] [CommGroup T]
  (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
  (FZ : Subgroup.center H →* Subgroup.center H)
  (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
  (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z))
  (model : G ≃* (quotientFrobenius j FH FT FZ hFZ hjF).eqLocus
    (MonoidHom.id ((H × T) ⧸ OddDOriginalDiagonalQuotientR57.diagonalKernel j)))
  (hN : N = (rationalSpin j FH FT FZ hFZ hjF).range.comap model.toMonoidHom)
  (Ubar : Subgroup H)
  (hU : (Subgroup.subgroupOf (U selected.val) N) = (originalU FH Ubar).map (spinIntoN j FH FT FZ hFZ hjF N model hN))
  (Pbar EH : Subgroup H) (hEP : EH ≤ Pbar)
  [hRadicalNormal : (Ubar.subgroupOf Pbar).Normal]
  {S Fq K : Type*} [Fintype S] [DecidableEq S]
  [Field Fq] [Finite Fq] [Field K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K]
  (lengths : S → ℕ) (coeff : S → Fq)
  (hcoeff : ∀ v, coeff v ≠ 0) (hodd : ∀ v, Odd (lengths v))
  (piK : H →* (ChainMatrix (F := K) lengths)ˣ)
  (piF : fixedSpin FH →* (ChainMatrix (F := Fq) lengths)ˣ)
  (rootCount : ℕ) (x : Fin rootCount → K → H)
  (y : Fin rootCount → K → (ChainMatrix (F := K) lengths)ˣ)
  (scale : Fin rootCount → K)
  (hroot : OriginalRootInput lengths coeff hcoeff hodd FH Pbar Ubar piK piF rootCount x y scale)
  (hj : Function.Injective j)
  (p : ℕ) [Fact p.Prime] [CharP Fq p] [Algebra (ZMod p) Fq]
  (psi : AddChar (ZMod p) ℂ) (htwo : (2 : Fq) ≠ 0)
  (Xmatrix : ChainMatrix (F := Fq) lengths)
  (hcentral : ∀ b ∈ EH,
    (piK b).val * Xmatrix.map (algebraMap Fq K) * ((piK b)⁻¹).val =
      Xmatrix.map (algebraMap Fq K))
  (hformula : ∀ u : originalU FH Ubar,
    (thetaInSubgroup N (U selected.val) (hUN selected.val) (theta selected.val)) (baseRadicalMap j FH FT FZ hFZ hjF N model hN (Subgroup.subgroupOf (U selected.val) N) Ubar hU u) =
      psi (Algebra.trace (ZMod p) Fq (Matrix.trace
        (Xmatrix * cayley (2 : Fq)⁻¹ (2 : Fq)⁻¹ (piF u.val).val))))
  {A : Type} [Group A]
  (zH : Subgroup.center H) (minusOne : Subgroup.center A)
  (volumeH : (Fin (2*s) → ZMod 2) → H)
  (cliff : H →* A) (generator : Fin (2*s) → A)
  (FA : A →* A) (delta : Fin (2*s) → ZMod 2)
  (hVolume : OddDOriginalVolumeRelationsR59.OriginalVolumeInput
    zH minusOne volumeH cliff generator FH FA delta)
  (hSigned : OriginalSignedInput zH EH volumeH)
  (hzH : zH*zH=1) (hz : (zH : H) ≠ 1)
  (hnegative : (scalarCharacter zH minusOne volumeH cliff generator FH FA delta hVolume EH hSigned
    j FT FZ hFZ hjF model rho
    (scalarGenerator zH minusOne volumeH cliff generator FH FA delta hVolume EH hSigned) : ℂ) = -1)
  [hPerfect : Group.IsPerfect N] [hSimple : IsSimpleGroup (N ⧸ Subgroup.center N)]
  (hcentre : OriginalFiniteCentreInput p FH) (hpsi : psi ≠ 1)
  (n : ℕ) (hn : 5 ≤ n) (hChainDimension : ∑ v, lengths v = 2*n)
  (hBlockMultiplicity : ∀ d, (Finset.univ.filter (fun v => lengths v = d)).card ≤ 2)
  (hX : Xmatrix = shiftOperator lengths Fq)
  (blockEnum : Fin (2*s) ≃ S)
  (hSquares : ∀ i, generator i ^ 2 = (minusOne : A) ^ ((lengths (blockEnum i) - 1) / 2))
  (hCase : (∑ k, delta k) = 1)
  {ct_D ct_Dtilde : Type*} [Group ct_D] [Group ct_Dtilde]
  (ct_Ftilde : ct_Dtilde →* ct_Dtilde) (ct_q : ct_Dtilde →* ct_D)
  (ct_s : ct_D) (ct_hs4 : ct_s ^ 4 = 1)
  (ct_sTilde : ct_Dtilde) (ct_hqs : ct_q ct_sTilde = ct_s) (ct_hFsTilde : ct_Ftilde ct_sTilde = ct_sTilde)
  (ct_R : Subgroup ct_Dtilde) (ct_hR : ∀ x, x ∈ ct_R ↔ ct_Ftilde x = x)
  {ct_O ct_J ct_HO ct_HJ : Type*} [Group ct_HO] [Group ct_HJ]
  (ct_orthogonal : ct_O → Irr ct_HO) (ct_typeA : ct_J → Irr ct_HJ)
  (ct_hOrthogonal : Function.Injective ct_orthogonal) (ct_hTypeA : Function.Injective ct_typeA)
  (ct_cusp : ct_O) (ct_staircase : ct_J)
  (ct_hCuspRat : ∀ x, ∃ a : ℚ, ct_orthogonal ct_cusp x = (a : ℂ))
  (ct_hStaircaseRat : ∀ x, ∃ a : ℚ, ct_typeA ct_staircase x = (a : ℂ))
  (ct_coefficientO : (ℂ ≃ₐ[ℚ] ℂ) → ct_O → ct_O)
  (ct_coefficientJ : (ℂ ≃ₐ[ℚ] ℂ) → ct_J → ct_J)
  (ct_coefficientTuple : (ℂ ≃ₐ[ℚ] ℂ) → ct_O × ct_O × ct_J → ct_O × ct_O × ct_J)
  (ct_hCoefficientO : ∀ t v x, ct_orthogonal (ct_coefficientO t v) x = t (ct_orthogonal v x))
  (ct_hCoefficientJ : ∀ t j x, ct_typeA (ct_coefficientJ t j) x = t (ct_typeA j x))
  (ct_hCoefficientTuple : ∀ t (v w : ct_O) (j : ct_J),
    ct_coefficientTuple t (v, w, j) = (ct_coefficientO t v, ct_coefficientO t w, ct_coefficientJ t j))
  (ct_lineEquiv : ↥(ct_q.ker ⊓ ct_R) ≃* (G ⧸ N →* ℂˣ))
  (ct_character : ct_Dtilde → ct_O × ct_O × ct_J → Irr G)
  (ct_hG : BrauerRealisationInput G) (ct_hN : BrauerRealisationInput N)
  (ct_hcomplex : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
    ∃ tau : ℂ ≃ₐ[ℚ] ℂ,
      ∀ z : cyclotomicClosure, (sigma z : ℂ) = tau (z : ℂ))
  (ct_hSV : ∀ (sigma0 : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (tau0 : ℂ ≃ₐ[ℚ] ℂ) (r : ℕ),
    (∀ z : cyclotomicClosure, (sigma0 z : ℂ) = tau0 (z : ℂ)) →
    Nat.Coprime r (Monoid.exponent G) →
    (∀ z : cyclotomicClosure, z ^ Monoid.exponent G = 1 → sigma0 z = z ^ r) →
    ∀ label, Irr.galoisConjugate ct_hG sigma0 (ct_character ct_sTilde label) =
      ct_character (ct_sTilde ^ r) (ct_coefficientTuple tau0 label))
  (ct_hCentral : ∀ z : ↥(ct_q.ker ⊓ ct_R), ∀ label,
    ct_character (ct_sTilde * z) label =
      (ct_character ct_sTilde label).twist ((ct_lineEquiv z).comp (QuotientGroup.mk' N)))
  (ct_hrho : rho = ct_character ct_sTilde (ct_cusp, ct_cusp, ct_staircase)),
  ∃ xi : Irr N, ∃ g : G,
    Irr.LiesAbove N.subtype xi rho ∧ Irr.LiesAbove Uin.subtype thetaN xi ∧
    Irr.automorphism (MulAut.conjNormal g) xi = chi ∧
    0 < Module.finrank ℂ (space chi.realization.representation
      (Uin.map (MulAut.conjNormal g).toMonoidHom)
      (VirtualFiberProduct.pullbackIrr
        ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)) ∧
    ∃ eM : originalLower Uin thetaN ≃*
        originalLower (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN),
      (∀ m, (eM m).val = (MulAut.conjNormal g) m.val) ∧
      (∀ m, (betaRepresentation xi.realization.representation Uin thetaN).character m =
        (betaRepresentation chi.realization.representation
          (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)).character
          (eM m)) ∧
      Module.finrank ℂ (space xi.realization.representation Uin thetaN) =
        Module.finrank ℂ (space chi.realization.representation
          (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)) ∧
      Representation.IsIrreducible (betaRepresentation chi.realization.representation
        (Uin.map (MulAut.conjNormal g).toMonoidHom)
        (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)) ∧
      ∃ beta : Irr (originalLower (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)),
        originalLower (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN) < ⊤ ∧
        (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN).degree = 1 ∧
        (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN).field = cyclotomicField p ∧
        (∀ m, beta m = (betaRepresentation chi.realization.representation
          (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)).character m) ∧
        beta.degree = 2^(s-1) ∧
        characterInnerProduct (beta : originalLower (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN) → ℂ)
          (fun m => chi m.val) = 1 ∧
        cyclotomicField p ≤ beta.field ∧ beta.field ≤ chi.field ⊔ cyclotomicField p ∧
        let iE0 := lowerInclusion j FH FT FZ hFZ hjF N model hN Uin Ubar hU Pbar EH hEP
          lengths coeff hcoeff hodd piK piF rootCount x y scale hroot hj p psi htwo
          thetaN Xmatrix hcentral hformula;
        (∀ b : originalFixed EH FH,
          (eM (iE0 b)).val = (MulAut.conjNormal g)
            (spinIntoN j FH FT FZ hFZ hjF N model hN b.val)) ∧
        (∀ b : originalFixed EH FH, beta (eM (iE0 b)) ∈ cyclotomicField 4) ∧
        (∀ tau : Irr N, Irr.LiesAbove N.subtype tau rho →
          (∀ b : originalFixed EH FH,
            projectorValue (Uin.map (MulAut.conjNormal g).toMonoidHom)
              (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)
              tau (eM (iE0 b)).val =
            projectorValue (Uin.map (MulAut.conjNormal g).toMonoidHom)
              (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)
              chi (eM (iE0 b)).val) → tau = chi) ∧
        chi.field ≤ cyclotomicField p ⊔ cyclotomicField 4 ∧
        beta.field ≤ cyclotomicField p ⊔ cyclotomicField 4 := by
  intro selected Uin thetaN
  intro H T _ _ j FH FT FZ hFZ hjF model hN
  intro Ubar hU Pbar EH hEP hRadicalNormal S Fq K _ _ _
  intro _ _ _ _ lengths coeff hcoeff hodd piK piF rootCount x
  intro y scale hroot hj p _ _ _ psi htwo Xmatrix hcentral
  intro hformula A _ zH minusOne volumeH cliff generator FA delta hVolume hSigned
  intro hzH hz hnegative hPerfect hSimple hcentre hpsi n hn hChainDimension hBlockMultiplicity hX
  intro blockEnum hSquares hCase
  intro ct_D ct_Dtilde _ _ ct_Ftilde ct_q ct_s ct_hs4 ct_sTilde ct_hqs ct_hFsTilde ct_R ct_hR
  intro ct_O ct_J ct_HO ct_HJ _ _ ct_orthogonal ct_typeA ct_hOrthogonal ct_hTypeA
  intro ct_cusp ct_staircase ct_hCuspRat ct_hStaircaseRat ct_coefficientO ct_coefficientJ
  intro ct_coefficientTuple ct_hCoefficientO ct_hCoefficientJ ct_hCoefficientTuple
  intro ct_lineEquiv ct_character ct_hG ct_hN ct_hcomplex ct_hSV ct_hCentral ct_hrho
  obtain ⟨xi, g0, hxi, htheta, hgxi, hpos, eM, hval, htrace, hdim, hirr,
      beta, hproper, hthetaDegree, hthetaField, hbetaTrace, hbetaDegree, hmult, hlower, hupper,
      himage, hvalues, hseparate⟩ :=
    OddDOriginalY1SelectedACSeparationR67.same_selected_case_C_separation
      (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
      (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
      (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
      (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
      (opp := opp) (hGGGR := hGGGR)
      (hs := hs) (hCusp := hCusp) (hHook := hHook) (hg := hg) (hh := hh)
      (hOG := hOG) (hOH := hOH) (hJordan := hJordan)
      (N := N) (hUN := hUN) (chi := chi) (hchi := hchi)
      j FH FT FZ hFZ hjF model hN Ubar hU Pbar EH hEP
      lengths coeff hcoeff hodd piK piF rootCount x y scale hroot hj p psi htwo
      Xmatrix hcentral hformula zH minusOne volumeH cliff generator FA delta hVolume hSigned
      hzH hz hnegative hcentre hpsi n hn hChainDimension hBlockMultiplicity hX blockEnum hSquares hCase
  have hpacketFour : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField 4 → sigma z = z) →
      Irr.LiesAbove N.subtype (Irr.galoisConjugate ct_hN sigma chi) rho := by
    intro sigma hfour
    obtain ⟨_, _, _, _, _, _, _, _, hpacket⟩ :=
      OddDOriginalY1FourFixedPacketR67.original_four_fixed_packet
        N ct_Ftilde ct_q ct_s ct_hs4 ct_sTilde ct_hqs ct_hFsTilde ct_R ct_hR
        ct_orthogonal ct_typeA ct_hOrthogonal ct_hTypeA ct_cusp ct_staircase
        ct_hCuspRat ct_hStaircaseRat ct_coefficientO ct_coefficientJ ct_coefficientTuple
        ct_hCoefficientO ct_hCoefficientJ ct_hCoefficientTuple ct_lineEquiv ct_character
        ct_hG ct_hN ct_hcomplex ct_hSV ct_hCentral rho ct_hrho sigma hfour
    exact (hpacket chi).mpr hchi
  refine ⟨xi, g0, hxi, htheta, hgxi, hpos, eM, hval, htrace, hdim, hirr,
    beta, hproper, hthetaDegree, hthetaField, hbetaTrace, hbetaDegree, hmult, hlower, hupper, ?_⟩
  let iE0 := lowerInclusion j FH FT FZ hFZ hjF N model hN Uin Ubar hU Pbar EH hEP
          lengths coeff hcoeff hodd piK piF rootCount x y scale hroot hj p psi htwo
          thetaN Xmatrix hcentral hformula
  have hfields := same_finite_image_upper_field chi
    (Uin.map (MulAut.conjNormal g0).toMonoidHom)
    (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g0).subgroupMap Uin).symm thetaN)
    ct_hN {tau | Irr.LiesAbove N.subtype tau rho} p beta
    (eM.toMonoidHom.comp iE0) hthetaField
    (same_beta_projector_value chi
      (Uin.map (MulAut.conjNormal g0).toMonoidHom)
      (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g0).subgroupMap Uin).symm thetaN)
      beta hirr hthetaDegree hbetaTrace)
    hupper hvalues hseparate hpacketFour
  exact ⟨himage, hvalues, hseparate, hfields.1, hfields.2⟩

end Feit.OddDOriginalY1SelectedACUpperFieldR67
