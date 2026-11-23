import Feit.CarterFixedTransportCentralizerR24
import Feit.HeckeOriginalComponentCharacterReturnR24

/-! The SAME identity-transport family determines a component extension with
the canonical corner correction B=1. Its generator is the original field
operator, and a preselected primitive and extension precede every response.
The original construction of W still requires hwhole and square normalization;
this consumer does not discharge those conditions or change a prescribed B. -/
noncomputable section
open scoped Classical
namespace Feit.CarterFixedPairComponentR24
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterGammaCanonicalReflectionR17 CarterGammaCoxeterPresentationR17
open CarterRelativeActionR14 CarterOffGammaRawReverseR15 CarterArbitraryMovingThetaR15
open CarterPositiveTransportFamilyR24 CarterFixedTransportCentralizerR24
open Representation PrimitiveIdempotentR2 HeckeLocalCornerCorrectionR18
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CyclicLiftSourceTransportR14 (lowerHom sourceUnit)

/-- The unit correction acts trivially in any literal idempotent corner. -/
theorem one_inner {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (e : A) (he : IsIdempotentElem e) (a : he.Corner) :
    (AlgEquiv.refl : A ≃ₐ[K] A) a.val =
      ((1 : he.Cornerˣ).val * a * (1 : he.Cornerˣ).inv).val := by
  change a.val = (1 * a * 1 : he.Corner).val
  rw [one_mul, mul_one]

theorem one_order {A : Type*} [Semiring A] (e : A)
    (he : IsIdempotentElem e) (n : ℕ) : (1 : he.Cornerˣ) ^ n = 1 := one_pow _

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

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "CP" => standardInducedSpace C (standardGeometry C (hg)) J hJ rho
local notation "R" => CarterOriginalCorrectedActionR16.induced C (hg) J hJ rho
local notation "M" => matrix C (And.left (And.right (And.right (And.right (And.right hstruct))))) (hroot hstruct) (hg)
  (allBaseChoices C) J rho W.T W.hTall W.hlin
local notation "HA" => CoxeterHeckePresentationR2.Algebra ℂ (M)
  (fun i => (W.parameter i : ℂ))

/-- The identity action on the full algebra is derived from the actual family. -/
theorem Q_conjugation (a : HA) :
    W.Q.val * (W.Phi a).toLinearMap * W.Q.inv =
      (W.Phi ((AlgEquiv.refl : (HA) ≃ₐ[ℂ] (HA)) a)).toLinearMap := by
  have hc := Q_commutes C hstruct hroot hlevi F J hJ rho Xi hext z r W (W.Phi a)
  change W.Q.val * (W.Phi a).toLinearMap = (W.Phi a).toLinearMap * W.Q.val at hc
  change W.Q.val * (W.Phi a).toLinearMap * W.Q.inv = (W.Phi a).toLinearMap
  calc
    _ = ((W.Phi a).toLinearMap * W.Q.val) * W.Q.inv :=
      congrArg (fun f : Module.End ℂ CP => f * W.Q.inv) hc
    _ = (W.Phi a).toLinearMap := by rw [mul_assoc, W.Q.val_inv, mul_one]

local notation "Conj" => Q_conjugation C hstruct hroot hlevi F J hJ rho Xi hext z r W
local notation "Cov" => CarterOriginalFixedCyclicReturnR24.covariance
  C (And.left (And.right (And.right (And.right (And.right hstruct))))) (hroot hstruct) (hg) F J hJ 1 (imageSimple_one C J)
    rho Xi hext z W.Q W.Q_value

variable (horder : orderOf F.phi = r)

include horder in
theorem Q_order : W.Q ^ orderOf F.phi = 1 := by
  rw [horder]
  exact W.Q_period

local notation "QPow" => Q_order C hstruct hroot hlevi F J hJ rho Xi hext z r W horder

/-- One prescribed primitive-range extension, before every coefficient response. -/
def primitiveExtension (e : HA) (he : IsIdempotentElem e) (pi : he.Corner) :
    Representation ℂ (Ambient F.phi) (LinearMap.range (W.Phi pi.val).toLinearMap) :=
  HeckeOriginalPrimitiveExtensionR18.extension (R) W.Phi e he W.Q
    (AlgEquiv.refl : (HA) ≃ₐ[ℂ] (HA)) (Conj) 1 (one_inner (K := ℂ) e he) F.phi (Cov) (QPow) (one_order e he (orderOf F.phi)) pi

/-- The corresponding whole component uses the same internally chosen correction. -/
def componentExtension (e : HA) (he : IsIdempotentElem e) :
    Representation ℂ (Ambient F.phi) (LinearMap.range (W.Phi e).toLinearMap) :=
  representation (K := ℂ) (V := LinearMap.range (W.Phi e).toLinearMap) F.phi (localRepresentation (R) W.Phi e)
    (correction (R) W.Phi e he W.Q (AlgEquiv.refl : (HA) ≃ₐ[ℂ] (HA)) (Conj) 1 (one_inner (K := ℂ) e he))
    (correction_covariance (R) W.Phi e he W.Q (AlgEquiv.refl : (HA) ≃ₐ[ℂ] (HA)) (Conj) 1 (one_inner (K := ℂ) e he)
      F.phi.toMonoidHom (Cov))
    (correction_pow (R) W.Phi e he W.Q (AlgEquiv.refl : (HA) ≃ₐ[ℂ] (HA)) (Conj) 1 (one_inner (K := ℂ) e he)
      (orderOf F.phi) (QPow) (one_order e he (orderOf F.phi)))

local notation "Ext" => primitiveExtension C hstruct hroot hlevi F J hJ rho Xi hext z r W horder
local notation "Comp" => componentExtension C hstruct hroot hlevi F J hJ rho Xi hext z r W horder

theorem corner_range_fixed (e : HA) (he : IsIdempotentElem e) (pi : he.Corner)
    (x : LinearMap.range (W.Phi pi.val).toLinearMap) :
    W.Phi e (x : CP) = (x : CP) := by
  obtain ⟨v, hv⟩ := x.property
  have hs := (HeckeCornerOriginalRangeR18.image_support (R) W.Phi e he pi).1
  have ht := congrArg (fun a : IntertwiningMap (R) (R) => a v) hs
  change W.Phi e (W.Phi pi.val v) = W.Phi pi.val v at ht
  change W.Phi pi.val v = (x : CP) at hv
  exact hv ▸ ht

theorem primitiveExtension_inl (e : HA) (he : IsIdempotentElem e) (pi : he.Corner) (g : G) :
    ((Ext) e he) pi (SemidirectProduct.inl g) = (W.Phi pi.val).range.toRepresentation g :=
  HeckeOriginalPrimitiveExtensionR18.extension_inl (R) W.Phi e he W.Q
    (AlgEquiv.refl : (HA) ≃ₐ[ℂ] (HA)) (Conj) 1 (one_inner (K := ℂ) e he) F.phi (Cov) (QPow) (one_order e he (orderOf F.phi)) pi g

/-- No B factor remains: the generator is literal original Q on the same range. -/
theorem primitiveExtension_generator (e : HA) (he : IsIdempotentElem e) (pi : he.Corner)
    (x : LinearMap.range (W.Phi pi.val).toLinearMap) :
    (((Ext) e he) pi (generatorElement F.phi) x : CP) = W.Q.val (x : CP) := by
  have hv := HeckeOriginalPrimitiveExtensionR18.extension_generator_apply
    (R) W.Phi e he W.Q (AlgEquiv.refl : (HA) ≃ₐ[ℂ] (HA)) (Conj) 1 (one_inner (K := ℂ) e he) F.phi (Cov) (QPow) (one_order e he (orderOf F.phi)) pi x
  change (((Ext) e he) pi (generatorElement F.phi) x : CP) = W.Q.val (W.Phi e (x : CP)) at hv
  exact hv.trans (congrArg W.Q.val
    (corner_range_fixed C hstruct hroot hlevi F J hJ rho Xi hext z r W e he pi x))

theorem primitiveExtension_field_value (e : HA) (he : IsIdempotentElem e) (pi : he.Corner)
    (x : LinearMap.range (W.Phi pi.val).toLinearMap) (g : G) :
    ((((Ext) e he) pi (generatorElement F.phi) x : CP).val g) =
      (sourceUnit F.phi (C.levi J) (C.representative 1) Xi).val
        ((x : CP).val (F.phi.symm g)) := by
  exact (congrArg (fun f : CP => f.val g)
    (primitiveExtension_generator C hstruct hroot hlevi F J hJ rho Xi hext z r W horder e he pi x)).trans
      (Q_field_value C hstruct hroot hlevi F J hJ rho Xi hext z r W (x : CP) g)

theorem componentExtension_generator (e : HA) (he : IsIdempotentElem e) (x : LinearMap.range (W.Phi e).toLinearMap) :
    (((Comp) e he) (generatorElement F.phi) x : CP) = W.Q.val (x : CP) := by
  have hgen :=
    representation_generator (K := ℂ) (V := LinearMap.range (W.Phi e).toLinearMap) F.phi (localRepresentation (R) W.Phi e)
      (correction (R) W.Phi e he W.Q (AlgEquiv.refl : (HA) ≃ₐ[ℂ] (HA)) (Conj) 1 (one_inner (K := ℂ) e he))
      (correction_covariance (R) W.Phi e he W.Q (AlgEquiv.refl : (HA) ≃ₐ[ℂ] (HA)) (Conj) 1 (one_inner (K := ℂ) e he)
        F.phi.toMonoidHom (Cov))
      (correction_pow (R) W.Phi e he W.Q (AlgEquiv.refl : (HA) ≃ₐ[ℂ] (HA)) (Conj) 1 (one_inner (K := ℂ) e he)
        (orderOf F.phi) (QPow) (one_order e he (orderOf F.phi)))
  have hv := correction_apply (R) W.Phi e he W.Q (AlgEquiv.refl : (HA) ≃ₐ[ℂ] (HA)) (Conj) 1 (one_inner (K := ℂ) e he) x
  change _ = W.Q.val (W.Phi e (x : CP)) at hv
  exact (congrArg (fun f : Module.End ℂ (LinearMap.range (W.Phi e).toLinearMap) =>
    (f x : CP)) hgen).trans (hv.trans (congrArg W.Q.val
      (corner_range_fixed C hstruct hroot hlevi F J hJ rho Xi hext z r W e he 1 x)))

local instance responseInvPair (sigma : ℂ ≃+* ℂ) :
    RingHomInvPair sigma.toRingHom sigma.symm.toRingHom := RingHomInvPair.of_ringEquiv sigma

local instance responseInvPairSymm (sigma : ℂ ≃+* ℂ) :
    RingHomInvPair sigma.symm.toRingHom sigma.toRingHom := RingHomInvPair.of_ringEquiv_symm sigma

/-- The fixed primitive extension and whole component have one common response.
Only e-stability is needed for B=1; no separate B-fixedness premise is supplied. -/
theorem exists_common_return (e : HA) (he : IsIdempotentElem e) [IsSimpleRing he.Corner] (pi : he.Corner) (hpi : IsPrimitive pi)
    (sigma : ℂ ≃+* ℂ) (S : CP ≃ₛₗ[sigma.toRingHom] CP)
    (hE : ∀ x, S (W.Phi e x) = W.Phi e (S x))
    (nu : Ambient F.phi ⧸ normal F.phi →* ℂˣ)
    (hSrho : ∀ g x, S ((R) g x) = (R) g (S x))
    (hSQ : ∀ x, S (W.Q.val x) = (nu (generator F.phi) : ℂ) • W.Q.val (S x)) :
    ∃ T : LinearMap.range (W.Phi pi.val).toLinearMap ≃ₛₗ[sigma.toRingHom]
        LinearMap.range (W.Phi pi.val).toLinearMap,
      (∀ a x, T (((Ext) e he) pi a x) =
        (nu (QuotientGroup.mk' (normal F.phi) a) : ℂ) • ((Ext) e he) pi a (T x)) ∧
      (∀ a, sigma (Representation.character (k := ℂ) (V := LinearMap.range (W.Phi pi.val).toLinearMap) (((Ext) e he) pi) a) =
        (nu (QuotientGroup.mk' (normal F.phi) a) : ℂ) * Representation.character (k := ℂ) (V := LinearMap.range (W.Phi pi.val).toLinearMap) (((Ext) e he) pi) a) ∧
      (∀ a, sigma (Representation.character (k := ℂ) (V := LinearMap.range (W.Phi e).toLinearMap) ((Comp) e he) a) =
        (nu (QuotientGroup.mk' (normal F.phi) a) : ℂ) * Representation.character (k := ℂ) (V := LinearMap.range (W.Phi e).toLinearMap) ((Comp) e he) a) := by
  exact HeckeOriginalComponentCharacterReturnR24.exists_common_return
    (rho := (R)) (Phi := W.Phi) (e := e) (he := he) (pi := pi)
    (Q := W.Q) (delta := (AlgEquiv.refl : (HA) ≃ₐ[ℂ] (HA))) (hQ := (Conj)) (B := 1) (hinner := (one_inner (K := ℂ) e he))
    (psi := F.phi) (hcov := (Cov)) (hQr := (QPow)) (hBr := (one_order e he (orderOf F.phi)))
    (hpi := hpi) (sigma := sigma) (S := S) (hE := hE) (nu := nu)
    (hSrho := hSrho) (hSQ := hSQ) (hB := hE)

end Feit.CarterFixedPairComponentR24
