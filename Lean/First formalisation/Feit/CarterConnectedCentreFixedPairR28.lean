import Feit.CarterOriginalFixedPairR26

/-! Manuscript Proposition 4.11 under a precise published background input.

The input below is the connected-centre full-reflection theorem of
Geck--Malle 3.2.5 (pp. 227--228), with the canonical unequal-degree subgroup
identified in Lusztig (8.5.13), p. 266, and 8.3, pp. 254--256. It is an
explicit E2/U source interface, not a theorem about arbitrary split BN data.
Its use for the manuscript requires interpreting C as the SAME rational-point
root/BN datum of the original split connected reductive group with connected
algebraic centre, with its actual Levi, cuspidal stabilizer and rank-one
generators. No inhabitant of that external interpretation is constructed here.
The source is universal in the cuspidal datum and independent of F, Xi, chi,
extensions, coefficient twists and matched pairs. It includes P = G; properness
occurs only in the final matched-pair clause, as in the manuscript.

The deduction reuses the accepted original fixed-pair proof. It exposes the
literal induced isotypic component and transports the common quotient line to
the actual cyclic automorphism group, retaining the prescribed lower extension.
-/
noncomputable section
namespace Feit.CarterConnectedCentreFixedPairR28
open Representation
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CyclicAutomorphismAmbient
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal transportedLine)
open CyclicLiftSourceTransportR14 (lowerHom)

/-- Proof-local factoring of coefficient-line transport along a retraction.
The original source maps and all compatibilities are supplied below by the
already proved actual Levi projection; this is not a new manuscript input. -/
private theorem coefficient_line_retraction
    {H L A : Type*} [Group H] [Group L] [Group A]
    (pr : H →* L) (incl : L →* H) (hpi : ∀ l, pr (incl l) = l)
    (rH : H →* A) (rL : L →* A)
    (hi : ∀ l, rH (incl l) = rL l) (hp : ∀ h, rL (pr h) = rH h)
    (cH : H → ℂ) (cL : L → ℂ) (hc : ∀ h, cH h = cL (pr h))
    (gamma : ℂ ≃+* ℂ) (a : A →* ℂˣ) :
    (∀ h, gamma (cH h) = (a (rH h) : ℂ) * cH h) ↔
      ∀ l, gamma (cL l) = (a (rL l) : ℂ) * cL l := by
  constructor
  · intro H l
    have h := H (incl l)
    rw [hc, hpi, hi] at h
    exact h
  · intro H h
    rw [hc, H, hp]

/-- The whole coefficient-line equivalence is factored before introducing
the original root datum, so its proof does not repeatedly unfold that datum. -/
private theorem galois_line_retraction
    {H L A : Type*} [Group H] [Group L] [Group A] [Finite H] [Finite L]
    (pr : H →* L) (incl : L →* H) (hpi : ∀ l, pr (incl l) = l)
    (rH : H →* A) (rL : L →* A)
    (hi : ∀ l, rH (incl l) = rL l) (hp : ∀ h, rL (pr h) = rH h)
    (cH : Irr H) (cL : Irr L) (hc : ∀ h, cH h = cL (pr h))
    (hH : BrauerRealisationInput H)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (gamma : ℂ ≃+* ℂ)
    (hgamma : ∀ z : cyclotomicClosure, gamma (z : ℂ) = (sigma z : ℂ))
    (a : A →* ℂˣ) :
    Irr.galoisConjugate hH sigma cH = cH.twist (a.comp rH) ↔
      ∀ l, (sigma (cL.closureValue l) : ℂ) = (a (rL l) : ℂ) * cL l := by
  have ht := coefficient_line_retraction pr incl hpi rH rL hi hp
    cH cL hc gamma a
  rw [CyclotomicComplexCharacterCompatibilityR25.galois_twist_iff
    sigma gamma hgamma hH cH]
  constructor
  · intro H l
    have hl := ht.mp H l
    rw [CyclotomicComplexCharacterCompatibilityR25.character_value
      sigma gamma hgamma cL l] at hl
    exact hl
  · intro H
    apply ht.mpr
    intro l
    rw [CyclotomicComplexCharacterCompatibilityR25.character_value
      sigma gamma hgamma cL l]
    exact H l

/-- Literal character precomposition, proved before the original large carrier
is instantiated. Irreducibility witnesses only package the same two actions. -/
private theorem ordinary_comp_value
    {H L : Type*} [Group H] [Group L] {d : ℕ}
    (Xi : Representation ℂ L (Fin d → ℂ)) (pr : H →* L)
    (hXi : IsIrreducible Xi) (hP : IsIrreducible (Xi.comp pr)) (h : H) :
    (Irr.ofOrdinary { dimension := d, representation := Xi.comp pr, irreducible := hP }) h =
      (Irr.ofOrdinary { dimension := d, representation := Xi, irreducible := hXi }) (pr h) := rfl

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)

/-- Published connected-centre background on the exact original carrier.
The source-to-carrier interpretation stated above remains external. In
particular, StructuralDomain alone does not assert connected algebraic centre. -/
structure ConnectedCentreWholeReflectionInput : Prop where
  whole : ∀ (J : Finset I), J ⊆ b.support → ∀ (d : ℕ)
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)),
    IsIrreducible rho → Cuspidal C J rho → ∀ w : D.W,
      pairStabilizes C J rho w ↔
        w ∈ CarterGammaSimpleFamilyR17.reflectionSubgroup
          C hstruct.2.2.2.2.1 (hroot hstruct)
          (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho

variable (hconnected : ConnectedCentreWholeReflectionInput C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (Xi : Representation ℂ (carrier F.phi (C.levi J) 1) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) 1 l) = rho l)
  (hAmbient : BrauerRealisationInput (Ambient F.phi))
  (hHP : BrauerRealisationInput (carrier F.phi (C.parabolic b J) 1))

local notation "geo" => standardGeometry C (original_geometry C hstruct hroot hlevi)
local notation "Z" => standardInflated C (geo) J hJ rho
local notation "HP" => carrier F.phi (C.parabolic b J) 1
local notation "N" => normal F.phi
local notation "HL" => carrier F.phi (C.levi J) 1
local notation "Lhat" => Irr.ofOrdinary
  (CyclicLiftFiniteCyclotomicModelR16.ordinary F.phi (C.levi J) 1 rho Xi hext hirr)
local notation "Yhat" => inflatedCharacter C F J hJ rho hirr Xi hext (geo)
local notation "Alpha" => CarterOriginalNormalSourceCharacterR25.normalCharacter
  C (geo) F J hJ rho hirr
local notation "NormalInd" => Representation.ind (Subgroup.subtype (C.parabolic b J)) (Z)
local notation "XiP" => CarterOriginalAmbientCoinductionR25.sourceInflation C (geo) F J hJ Xi
local notation "Induced" => Representation.ind (Subgroup.subtype (HP)) (XiP)
local notation "IndSpace" => Representation.IndV (Subgroup.subtype (HP)) (XiP)
local notation "NormalInduced" => MonoidHom.comp (Induced)
  (SemidirectProduct.inl : G →* Ambient F.phi)
local notation "proj" => (SemidirectProduct.rightHom : Ambient F.phi →* Subgroup.zpowers F.phi)

/-- The prescribed Levi extension and its actual parabolic inflation have
exactly the same coefficient line on E. No new character or realization is
selected, and no Brauer realization for the Levi carrier is assumed. -/
private theorem inflated_line_iff_geometry (hgeo : StandardLeviSplits C)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (gamma : ℂ ≃+* ℂ)
    (hgamma : ∀ z : cyclotomicClosure, gamma (z : ℂ) = (sigma z : ℂ))
    (a : Subgroup.zpowers F.phi →* ℂˣ) :
    Irr.galoisConjugate hHP sigma (inflatedCharacter C F J hJ rho hirr Xi hext hgeo) =
      (inflatedCharacter C F J hJ rho hirr Xi hext hgeo).twist (a.comp ((proj).comp (Subgroup.subtype (HP)))) ↔
      ∀ h : HL, (sigma ((Lhat).closureValue h) : ℂ) =
        (a ((proj) (h : Ambient F.phi)) : ℂ) * (Lhat) h := by
  classical
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  let pr := CyclicLiftLeviProjectionR25.cyclicProjection F.phi
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
    (F.parabolic_map b J) (F.levi_map J) (F.radical_map b J)
  let incl := CyclicLiftLeviProjectionR25.inclusion F.phi
    (C.parabolic b J) (C.levi J) le_sup_left
  have hval (h : HP) : (inflatedCharacter C F J hJ rho hirr Xi hext hgeo) h = (Lhat) (pr h) := by
    exact ordinary_comp_value Xi pr
      (CyclicLiftFiniteCyclotomicModelR16.original_irreducible
        F.phi (C.levi J) 1 rho Xi hext hirr)
      ((CyclicLiftLeviInflationExplicitR25.inflation_irreducible_iff F.phi
        (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
        (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
        (F.parabolic_map b J) (F.levi_map J) (F.radical_map b J) Xi).mpr
          (CyclicLiftFiniteCyclotomicModelR16.original_irreducible
            F.phi (C.levi J) 1 rho Xi hext hirr)) h
  have hright (h : HP) : (proj) (pr h : Ambient F.phi) = (proj) (h : Ambient F.phi) := by
    exact congrArg (quotientEquiv F.phi)
      (CyclicLiftLeviProjectionR25.projection_ambient_quotient F.phi
        (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
        (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
        (F.parabolic_map b J) (F.levi_map J) (F.radical_map b J) h)
  have hpi (h : HL) : pr (incl h) = h :=
    CyclicLiftLeviProjectionR25.projection_inclusion F.phi
      (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
      (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
      (F.parabolic_map b J) (F.levi_map J) (F.radical_map b J) h
  have hi (h : HL) : (proj) (incl h : Ambient F.phi) = (proj) (h : Ambient F.phi) := by
    exact congrArg (proj) (Subgroup.coe_inclusion
      (CyclicLiftLeviProjectionR25.carrier_le F.phi
        (C.parabolic b J) (C.levi J) le_sup_left) h)
  exact galois_line_retraction pr incl hpi
    ((proj).comp (Subgroup.subtype (HP))) ((proj).comp (Subgroup.subtype (HL)))
    hi hright (inflatedCharacter C F J hJ rho hirr Xi hext hgeo) (Lhat) hval hHP sigma gamma hgamma a

/-- Instantiate the geometry-level transport at the SAME constructed original geometry. -/
theorem inflated_line_iff
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (gamma : ℂ ≃+* ℂ)
    (hgamma : ∀ z : cyclotomicClosure, gamma (z : ℂ) = (sigma z : ℂ))
    (a : Subgroup.zpowers F.phi →* ℂˣ) :
    Irr.galoisConjugate hHP sigma (Yhat) =
      (Yhat).twist (a.comp ((proj).comp (Subgroup.subtype (HP)))) ↔
      ∀ h : HL, (sigma ((Lhat).closureValue h) : ℂ) =
        (a ((proj) (h : Ambient F.phi)) : ℂ) * (Lhat) h := by
  exact inflated_line_iff_geometry (C := C) (F := F) (J := J) (hJ := hJ)
    (rho := rho) (hirr := hirr) (Xi := Xi) (hext := hext) (hHP := hHP)
    (geo) sigma gamma hgamma a

include hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp in
/-- The manuscript conclusion, with the actual cyclic group E, prescribed
lower extension, literal induced isotypic component, and a unique common line.
The universal published source is an explicit hypothesis, not a kernel axiom. -/
theorem fixed_pair (chi : Irr G)
    (hocc : Feit.characterInnerProduct (NormalInd).character (chi : G → ℂ) ≠ 0) :
    ∃ (Xhat : Irr (Ambient F.phi)) (W : Subrepresentation (Induced)),
      (∀ g, Xhat (SemidirectProduct.inl g) = chi g) ∧
      (∀ a : Subgroup.zpowers F.phi, ∀ g, chi (a.val g) = chi g) ∧
      (∀ x : IndSpace,
        x ∈ W.toSubmodule ↔
          (Representation.asModuleEquiv (NormalInduced)).symm x ∈
            isotypicComponent (MonoidAlgebra ℂ G) (Representation.asModule (NormalInduced))
              (Representation.asModule chi.realization.representation)) ∧
      (∀ a, Representation.character (k := ℂ) (V := W.toSubmodule)
          W.toRepresentation a =
        Feit.characterInnerProduct (NormalInd).character (chi : G → ℂ) * Xhat a) ∧
      (∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure),
        FixesFieldInCyclotomicClosure (sourceCharacter C J rho hirr).field sigma →
        FixesFieldInCyclotomicClosure chi.field sigma →
        ∃ a : Subgroup.zpowers F.phi →* ℂˣ,
          (∀ h : HL, (sigma ((Lhat).closureValue h) : ℂ) =
            (a ((proj) (h : Ambient F.phi)) : ℂ) * (Lhat) h) ∧
          Irr.galoisConjugate hHP sigma (Yhat) =
            (Yhat).twist (a.comp ((proj).comp (Subgroup.subtype (HP)))) ∧
          Irr.galoisConjugate hAmbient sigma Xhat = Xhat.twist (a.comp (proj)) ∧
          ∀ a' : Subgroup.zpowers F.phi →* ℂˣ,
            (∀ h : HL, (sigma ((Lhat).closureValue h) : ℂ) =
              (a' ((proj) (h : Ambient F.phi)) : ℂ) * (Lhat) h) → a' = a) ∧
      (Subgroup.zpowers F.phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥ →
        Subgroup.center G = ⊥ → C.parabolic b J < ⊤ →
        chi.field ≤ (sourceCharacter C J rho hirr).field →
        ∃ M : CyclotomicMatchedPairData N HP
            (chi.realization.pullbackOfEquiv (normalEquiv F.phi).symm) (conjugationImage N),
          M.alpha = (Alpha) ∧
          (∀ a, (M.upper.character a : ℂ) = Xhat a) ∧
          (∀ h, (M.lower.character h : ℂ) = (Yhat) h)) := by
  classical
  letI := lowerNormal F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
  have hwhole := hconnected.whole J hJ d rho hirr hcusp
  obtain ⟨E, hEirr, e, he, hs, hprojector, pi, hpi, t,
      hEinl, hXnormal, hinvariant, hgen, hcomponent, hAlphaField, hThetaField,
      hYnormal, hXnormal', himage, hmultiple, hreturn, hmatched⟩ :=
    CarterOriginalFixedPairR26.exists_fixed_pair C F J hJ rho hirr Xi hext
      hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2 hcusp hwhole
      hAmbient hHP chi hocc
  let Xhat : Irr (Ambient F.phi) := Irr.ofOrdinary
    { dimension := chi.realization.dimension, representation := E, irreducible := hEirr }
  let W := CarterOriginalInducedIsotypicR25.inducedComponent
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ rho hirr hcusp Xi hext hwhole e he
  refine ⟨Xhat, W, hXnormal, hinvariant, himage, hmultiple, ?_, hmatched⟩
  intro sigma hfixLambda hfixChi
  obtain ⟨gamma, hgamma, nu, hA, hX, hY, huniq⟩ := hreturn sigma hfixLambda hfixChi
  let aq := transportedLine F.phi (C.levi J) 1
    (F.levi_map J) (Subgroup.one_mem _) (orderOf F.phi) rfl (map_one F.phi)
    (Subgroup.pow_mem (C.levi J) (Subgroup.one_mem _) (orderOf F.phi)) nu
  let a : Subgroup.zpowers F.phi →* ℂˣ := aq.comp (quotientEquiv F.phi).symm.toMonoidHom
  have hinfl : a.comp (proj) = aq.comp (QuotientGroup.mk' N) := by
    apply MonoidHom.ext
    intro x
    change aq ((quotientEquiv F.phi).symm x.right) = aq (QuotientGroup.mk' N x)
    exact congrArg aq ((quotientEquiv F.phi).symm_apply_apply (QuotientGroup.mk' N x))
  have hlower : a.comp ((proj).comp (Subgroup.subtype (HP))) =
      aq.comp ((QuotientGroup.mk' N).comp (Subgroup.subtype (HP))) := by
    apply MonoidHom.ext
    intro h
    exact DFunLike.congr_fun hinfl (h : Ambient F.phi)
  have hYa : Irr.galoisConjugate hHP sigma (Yhat) =
      (Yhat).twist (a.comp ((proj).comp (Subgroup.subtype (HP)))) := by
    rw [hlower]
    exact hY
  refine ⟨a, (inflated_line_iff C hstruct hroot hlevi F J hJ rho hirr Xi hext
    hHP sigma gamma hgamma a).mp hYa, hYa, ?_, ?_⟩
  · rw [hinfl]
    exact hX
  · intro a' ha'
    have hYa' := (inflated_line_iff C hstruct hroot hlevi F J hJ rho hirr Xi hext
      hHP sigma gamma hgamma a').mpr ha'
    let aq' := a'.comp (quotientEquiv F.phi).toMonoidHom
    have hqLower : Irr.galoisConjugate hHP sigma (Yhat) =
        (Yhat).twist (aq'.comp ((QuotientGroup.mk' N).comp (Subgroup.subtype (HP)))) := by
      have hi : aq'.comp ((QuotientGroup.mk' N).comp (Subgroup.subtype (HP))) =
          a'.comp ((proj).comp (Subgroup.subtype (HP))) := by
        apply MonoidHom.ext
        intro h
        rfl
      rw [hi]
      exact hYa'
    have hq := huniq aq' hqLower
    apply MonoidHom.ext
    intro z
    have hz := DFunLike.congr_fun hq ((quotientEquiv F.phi).symm z)
    change a' ((quotientEquiv F.phi) ((quotientEquiv F.phi).symm z)) =
      aq ((quotientEquiv F.phi).symm z) at hz
    rw [MulEquiv.apply_symm_apply] at hz
    exact hz

end Feit.CarterConnectedCentreFixedPairR28
