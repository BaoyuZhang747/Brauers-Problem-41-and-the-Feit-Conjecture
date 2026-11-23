import Feit.CarterFixedPairComponentR24
import Feit.CommutantCharacterFixedReturnR24
import Feit.HeckeOriginalPrimitiveNormalR24

/-! The original identity-transport family and primitive extension are fixed
before the coefficient response. Fixing the normal constituent character
replaces a supplied fixed-component or fixed-primitive condition. The same
quotient character returns the primitive extension and its whole component.
The construction of W still retains the original hwhole/square boundary. -/
noncomputable section
open scoped Classical
namespace Feit.CarterFixedPairCharacterReturnR25
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterGammaCanonicalReflectionR17 CarterGammaCoxeterPresentationR17
open CarterRelativeActionR14 CarterOffGammaRawReverseR15 CarterArbitraryMovingThetaR15
open CarterPositiveTransportFamilyR24 CarterFixedTransportCentralizerR24
open CarterFixedPairComponentR24
open Representation PrimitiveIdempotentR2 HeckeLocalCornerCorrectionR18
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CyclicLiftSourceTransportR14 (lowerHom)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative 1)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (lowerHom F.phi (C.levi J) (C.representative 1) l) = rho l)
  (z : ℚ) (r : ℕ)
  (W : TransportFamily C hstruct hroot hlevi F J hJ 1 (imageSimple_one C J)
    rho Xi hext z r)
  (horder : orderOf F.phi = r)
  (e : CoxeterHeckePresentationR2.Algebra ℂ
    (matrix C hstruct.2.2.2.2.1 (hroot hstruct)
      (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho
      W.T W.hTall W.hlin) (fun i => (W.parameter i : ℂ)))
  (he : IsIdempotentElem e)

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "CP" => standardInducedSpace C (standardGeometry C (hg)) J hJ rho
local notation "R" => CarterOriginalCorrectedActionR16.induced C (hg) J hJ rho
local notation "M" => matrix C (And.left (And.right (And.right (And.right (And.right hstruct)))))
  (hroot hstruct) (hg) (allBaseChoices C) J rho W.T W.hTall W.hlin
local notation "HA" => CoxeterHeckePresentationR2.Algebra ℂ (M)
  (fun i => (W.parameter i : ℂ))
local notation "Ext" => primitiveExtension C hstruct hroot hlevi F J hJ rho Xi hext z r W horder e he
local notation "Comp" => componentExtension C hstruct hroot hlevi F J hJ rho Xi hext z r W horder e he
local notation "Conj" => Q_conjugation C hstruct hroot hlevi F J hJ rho Xi hext z r W
local notation "Cov" => CarterOriginalFixedCyclicReturnR24.covariance
  C (And.left (And.right (And.right (And.right (And.right hstruct))))) (hroot hstruct) (hg)
    F J hJ 1 (imageSimple_one C J) rho Xi hext z W.Q W.Q_value
local notation "Inner" => one_inner (K := ℂ) e he
local notation "QPow" => Q_order C hstruct hroot hlevi F J hJ rho Xi hext z r W horder
local notation "BPow" => one_order e he (orderOf F.phi)

local instance responseInvPair (sigma : ℂ ≃+* ℂ) :
    RingHomInvPair sigma.toRingHom sigma.symm.toRingHom := RingHomInvPair.of_ringEquiv sigma
local instance responseInvPairSymm (sigma : ℂ ≃+* ℂ) :
    RingHomInvPair sigma.symm.toRingHom sigma.toRingHom := RingHomInvPair.of_ringEquiv_symm sigma

/-- The same prescribed primitive/whole extensions return with the given nu.
Only the normal character is fixed; neither e nor pi is assumed fixed by S. -/
theorem exists_character_fixed_return [IsSimpleRing he.Corner]
    (pi : he.Corner) (hpi : IsPrimitive pi)
    (sigma : ℂ ≃+* ℂ) (S : CP ≃ₛₗ[sigma.toRingHom] CP)
    (nu : Ambient F.phi ⧸ normal F.phi →* ℂˣ)
    (hSrho : ∀ g x, S ((R) g x) = (R) g (S x))
    (hSQ : ∀ x, S (W.Q.val x) = (nu (generator F.phi) : ℂ) • W.Q.val (S x))
    (hchar : ∀ g, sigma (Representation.character (k := ℂ) (G := G)
      (V := (IntertwiningMap.range (R) (R) (W.Phi pi.val)).toSubmodule)
      (W.Phi pi.val).range.toRepresentation g) =
      Representation.character (k := ℂ) (G := G)
      (V := (IntertwiningMap.range (R) (R) (W.Phi pi.val)).toSubmodule)
      (W.Phi pi.val).range.toRepresentation g) :
    ∃ T : LinearMap.range (W.Phi pi.val).toLinearMap ≃ₛₗ[sigma.toRingHom]
        LinearMap.range (W.Phi pi.val).toLinearMap,
      (∀ a x, T ((Ext) pi a x) =
        (nu (QuotientGroup.mk' (normal F.phi) a) : ℂ) • (Ext) pi a (T x)) ∧
      (∀ a, sigma (Representation.character (k := ℂ) (V := LinearMap.range (W.Phi pi.val).toLinearMap) ((Ext) pi) a) =
        (nu (QuotientGroup.mk' (normal F.phi) a) : ℂ) * Representation.character (k := ℂ) (V := LinearMap.range (W.Phi pi.val).toLinearMap) ((Ext) pi) a) ∧
      (∀ a, sigma (Representation.character (k := ℂ) (V := LinearMap.range (W.Phi e).toLinearMap) (Comp) a) =
        (nu (QuotientGroup.mk' (normal F.phi) a) : ℂ) * Representation.character (k := ℂ) (V := LinearMap.range (W.Phi e).toLinearMap) (Comp) a) := by
  letI : FiniteDimensional ℂ CP := inferInstance
  have hpiVal : IsIdempotentElem pi.val :=
    congrArg (fun a : he.Corner => a.val) hpi.idempotent
  have hp : IsIdempotentElem (W.Phi pi.val) := hpiVal.map W.Phi
  have hi := HeckeOriginalPrimitiveNormalR24.range_irreducible
    (G := G) (V := CP) («H» := (HA)) (R) W.Phi e he pi hpi
  obtain ⟨T, hT⟩ := CommutantCharacterFixedReturnR24.exists_semilinear_return
    (G := G) (V := CP) (rho := (R)) (C := W.Q)
    (hcomm := Q_commutes C hstruct hroot hlevi F J hJ rho Xi hext z r W)
    (psi := F.phi) (p := W.Phi pi.val) (hp := hp) (hirr := hi) (E := (Ext) pi)
    (hN := primitiveExtension_inl C hstruct hroot hlevi F J hJ rho Xi hext z r W horder e he pi)
    (hgen := primitiveExtension_generator C hstruct hroot hlevi F J hJ rho Xi hext z r W horder e he pi)
    (sigma := sigma) (S := S) (hSrho := hSrho) (nu := nu) (hSC := hSQ) (hchar := hchar)
  have ht (a : Ambient F.phi) : sigma (Representation.character (k := ℂ) (V := LinearMap.range (W.Phi pi.val).toLinearMap) ((Ext) pi) a) =
      (nu (QuotientGroup.mk' (normal F.phi) a) : ℂ) * Representation.character (k := ℂ) (V := LinearMap.range (W.Phi pi.val).toLinearMap) ((Ext) pi) a :=
    @CyclicComplexCharacterReturnR20.character_return
      ℂ (IntertwiningMap.range (R) (R) (W.Phi pi.val)).toSubmodule
      inferInstance
      (Submodule.addCommGroup (IntertwiningMap.range (R) (R) (W.Phi pi.val)).toSubmodule)
      (Submodule.module (IntertwiningMap.range (R) (R) (W.Phi pi.val)).toSubmodule)
      inferInstance (Ambient F.phi) inferInstance ((Ext) pi) sigma T
      (fun b => (nu (QuotientGroup.mk' (normal F.phi) b) : ℂ)) hT a
  refine ⟨T, hT, ht, ?_⟩
  exact (HeckeOriginalComponentCharacterReturnR24.character_return_iff
    (rho := (R)) (Phi := W.Phi) (e := e) (he := he) (pi := pi)
    (Q := W.Q) (delta := (AlgEquiv.refl : (HA) ≃ₐ[ℂ] (HA))) (hQ := (Conj))
    (B := 1) (hinner := (Inner)) (psi := F.phi) (hcov := (Cov))
    (hQr := (QPow)) (hBr := (BPow)) hpi sigma
    (fun a => (nu (QuotientGroup.mk' (normal F.phi) a) : ℂ))).mpr ht

local notation "hn" => CarterSourceFieldCharacterR15.representative_normalizes
  C (And.left (And.right (And.right (And.right (And.right hstruct)))))
    (hroot hstruct) J 1 (imageSimple_one C J)
local notation "E" => inducedExtension C hstruct hroot hlevi F J hJ 1
  (imageSimple_one C J) rho Xi hext r horder z W

/-- One original source response returns Xi, the fixed whole induced extension,
and the preselected primitive/whole component with the identical transported
quotient character. No ambient response or projector stability is supplied. -/
theorem exists_source_return [IsSimpleRing he.Corner]
    (pi : he.Corner) (hpi : IsPrimitive pi)
    (hirr : Representation.IsIrreducible rho) (sigma : ℂ ≃+* ℂ)
    (hfix : ∀ l : C.levi J, sigma (rho.character l) = rho.character l)
    (hchar : ∀ g, sigma (Representation.character (k := ℂ) (G := G)
      (V := (IntertwiningMap.range (R) (R) (W.Phi pi.val)).toSubmodule)
      (W.Phi pi.val).range.toRepresentation g) =
      Representation.character (k := ℂ) (G := G)
      (V := (IntertwiningMap.range (R) (R) (W.Phi pi.val)).toSubmodule)
      (W.Phi pi.val).range.toRepresentation g) :
    letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative 1)
      (F.levi_map J) (hn)
    ∃ nu : CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative 1) ⧸
        (CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
          (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative 1)) →* ℂˣ,
      ∃ A : (Fin d → ℂ) ≃ₛₗ[sigma.toRingHom] (Fin d → ℂ),
      ∃ AC : CP ≃ₛₗ[sigma.toRingHom] CP,
        let nu' := CyclicLiftQuotientR14.transportedLine F.phi (C.levi J)
          (C.representative 1) (F.levi_map J) (hn) r horder (F.fixes_representatives 1)
          (CarterRepresentativeDefectR15.power_mem_levi C J 1 r (one_pow r)) nu
        (∀ h x, A (Xi h x) = (nu (QuotientGroup.mk'
          ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
            (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative 1))) h) : ℂ) • Xi h (A x)) ∧
        (∀ f : CP, (AC f).val = CoinducedSemilinearReturnR13.pointwise sigma A f.val) ∧
        (∀ g f, AC ((R) g f) = (R) g (AC f)) ∧
        (∀ f : CP, AC (W.Q.val f) = (nu' (generator F.phi) : ℂ) • W.Q.val (AC f)) ∧
        (∀ a f, AC ((E) a f) =
          (nu' (QuotientGroup.mk' (normal F.phi) a) : ℂ) • (E) a (AC f)) ∧
        ∃ T : LinearMap.range (W.Phi pi.val).toLinearMap ≃ₛₗ[sigma.toRingHom]
            LinearMap.range (W.Phi pi.val).toLinearMap,
          (∀ a x, T ((Ext) pi a x) =
            (nu' (QuotientGroup.mk' (normal F.phi) a) : ℂ) • (Ext) pi a (T x)) ∧
          (∀ a, sigma (Representation.character (k := ℂ) (V := LinearMap.range (W.Phi pi.val).toLinearMap) ((Ext) pi) a) =
            (nu' (QuotientGroup.mk' (normal F.phi) a) : ℂ) * Representation.character (k := ℂ) (V := LinearMap.range (W.Phi pi.val).toLinearMap) ((Ext) pi) a) ∧
          (∀ a, sigma (Representation.character (k := ℂ) (V := LinearMap.range (W.Phi e).toLinearMap) (Comp) a) =
            (nu' (QuotientGroup.mk' (normal F.phi) a) : ℂ) * Representation.character (k := ℂ) (V := LinearMap.range (W.Phi e).toLinearMap) (Comp) a) := by
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative 1)
    (F.levi_map J) (hn)
  obtain ⟨nu, A, AC, hXi, hval, hnormal, hQret, hEret⟩ :=
    CarterOriginalFixedCyclicReturnR24.exists_return C hstruct.2.2.2.2.1 (hroot hstruct)
      (hg) F J hJ 1 (imageSimple_one C J) rho Xi hext r horder (one_pow r)
      z W.Q W.Q_value W.Q_period hirr sigma hfix
  refine ⟨nu, A, AC, hXi, hval, hnormal, hQret, hEret, ?_⟩
  exact exists_character_fixed_return C hstruct hroot hlevi F J hJ rho Xi hext
    z r W horder e he pi hpi sigma AC
    (CyclicLiftQuotientR14.transportedLine F.phi (C.levi J)
      (C.representative 1) (F.levi_map J) (hn) r horder (F.fixes_representatives 1)
      (CarterRepresentativeDefectR15.power_mem_levi C J 1 r (one_pow r)) nu)
    hnormal hQret hchar

end Feit.CarterFixedPairCharacterReturnR25
