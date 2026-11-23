import Feit.HeckeOriginalComponentCopiesR24
import Feit.HeckeOriginalComponentMultiplicityR24
import Feit.HeckeOriginalPrimitiveMovingReturnR24
import Feit.CyclicComplexCharacterReturnR20

/-! The positive, actual normal Hom multiplicity transfers the same character
twist between the whole corrected component and its prescribed primitive
extension. The primitive and extension precede every coefficient response;
the already proved moving return supplies their common twist. -/

noncomputable section
namespace Feit.HeckeOriginalComponentCharacterReturnR24
open Representation PrimitiveIdempotentR2 CyclicAutomorphismAmbient
open CyclicAutomorphismRepresentationR14 HeckeLocalCornerCorrectionR18

variable {G V H : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Ring H] [Algebra ℂ H] (rho : Representation ℂ G V)
  (Phi : H ≃ₐ[ℂ] IntertwiningMap rho rho) (e : H) (he : IsIdempotentElem e)
  [IsSimpleRing he.Corner] (pi : he.Corner)
  (Q : (Module.End ℂ V)ˣ) (delta : H ≃ₐ[ℂ] H)
  (hQ : ∀ a : H, Q.val * (Phi a).toLinearMap * Q.inv = (Phi (delta a)).toLinearMap)
  (B : he.Cornerˣ)
  (hinner : ∀ a : he.Corner, delta a.val = (B.val * a * B.inv).val)
  (psi : MulAut G) (hcov : ∀ g, Q.val * rho g * Q.inv = rho (psi g))
  (hQr : Q ^ orderOf psi = 1) (hBr : B ^ orderOf psi = 1)

local notation "R" => localRepresentation rho Phi e
local notation "M" => IntertwiningMap
  (Subrepresentation.toRepresentation (IntertwiningMap.range rho rho (Phi (Subtype.val pi)))) (R)
local notation "D" => correction rho Phi e he Q delta hQ B hinner
local notation "hv" => correction_covariance rho Phi e he Q delta hQ B hinner psi.toMonoidHom hcov
local notation "hr" => correction_pow rho Phi e he Q delta hQ B hinner (orderOf psi) hQr hBr
local notation "Ext" => HeckeOriginalPrimitiveExtensionR18.extension
  rho Phi e he Q delta hQ B hinner psi hcov hQr hBr pi
local notation "Comp" => representation psi (R) (D) (hv) (hr)

/-- Cancellation uses the derived positive dimension of the literal original
Hom space, not a supplied nonzero multiplicity or character decomposition. -/
theorem character_return_iff (hpi : IsPrimitive pi)
    (sigma : ℂ ≃+* ℂ) (chi : Ambient psi → ℂ) :
    (∀ a, sigma (Representation.character (Comp) a) =
      chi a * Representation.character (Comp) a) ↔
    (∀ a, sigma (Representation.character (Ext) a) =
      chi a * Representation.character (Ext) a) := by
  let m := Module.finrank ℂ (M)
  have hpos : 0 < m :=
    HeckeOriginalComponentMultiplicityR24.multiplicity_pos rho Phi e he pi hpi
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  have hc (a : Ambient psi) : Representation.character (Comp) a =
      (m : ℂ) * Representation.character (Ext) a :=
    HeckeOriginalComponentCopiesR24.character_eq_finrank_multiple
      rho Phi e he pi Q delta hQ B hinner psi hcov hQr hBr hpi a
  have hs (a : Ambient psi) : sigma (Representation.character (Comp) a) =
      (m : ℂ) * sigma (Representation.character (Ext) a) := by
    exact (congrArg sigma (hc a)).trans
      ((map_mul sigma (m : ℂ) (Representation.character (Ext) a)).trans
        (congrArg (fun z : ℂ => z * sigma (Representation.character (Ext) a))
          (map_natCast sigma m)))
  constructor
  · intro h a
    apply mul_left_cancel₀ hm
    calc
      (m : ℂ) * sigma (Representation.character (Ext) a) =
          sigma (Representation.character (Comp) a) := (hs a).symm
      _ = chi a * Representation.character (Comp) a := h a
      _ = chi a * ((m : ℂ) * Representation.character (Ext) a) :=
        congrArg (fun z : ℂ => chi a * z) (hc a)
      _ = (m : ℂ) * (chi a * Representation.character (Ext) a) :=
        mul_left_comm _ _ _
  · intro h a
    calc
      sigma (Representation.character (Comp) a) =
          (m : ℂ) * sigma (Representation.character (Ext) a) := hs a
      _ = (m : ℂ) * (chi a * Representation.character (Ext) a) :=
        congrArg (fun z : ℂ => (m : ℂ) * z) (h a)
      _ = chi a * ((m : ℂ) * Representation.character (Ext) a) :=
        mul_left_comm _ _ _
      _ = chi a * Representation.character (Comp) a :=
        congrArg (fun z : ℂ => chi a * z) (hc a).symm

local instance responseInvPair (sigma : ℂ ≃+* ℂ) :
    RingHomInvPair sigma.toRingHom sigma.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv sigma

local instance responseInvPairSymm (sigma : ℂ ≃+* ℂ) :
    RingHomInvPair sigma.symm.toRingHom sigma.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm sigma

/-- One already prescribed primitive extension, chosen before the response,
has the same return character as the entire corrected component. -/
theorem exists_common_return (hpi : IsPrimitive pi) (sigma : ℂ ≃+* ℂ)
    (S : V ≃ₛₗ[sigma.toRingHom] V)
    (hE : ∀ x, S (Phi e x) = Phi e (S x))
    (nu : Ambient psi ⧸ normal psi →* ℂˣ)
    (hSrho : ∀ g x, S (rho g x) = rho g (S x))
    (hSQ : ∀ x, S (Q.val x) = (nu (generator psi) : ℂ) • Q.val (S x))
    (hB : ∀ x, S (Phi B.val.val x) = Phi B.val.val (S x)) :
    ∃ T : LinearMap.range (Phi pi.val).toLinearMap ≃ₛₗ[sigma.toRingHom]
        LinearMap.range (Phi pi.val).toLinearMap,
      (∀ a x, T ((Ext) a x) =
        (nu (QuotientGroup.mk' (normal psi) a) : ℂ) • (Ext) a (T x)) ∧
      (∀ a, sigma (Representation.character (Ext) a) =
        (nu (QuotientGroup.mk' (normal psi) a) : ℂ) * Representation.character (Ext) a) ∧
      (∀ a, sigma (Representation.character (Comp) a) =
        (nu (QuotientGroup.mk' (normal psi) a) : ℂ) * Representation.character (Comp) a) := by
  obtain ⟨T, hT⟩ := HeckeOriginalPrimitiveMovingReturnR24.exists_semilinear_return
    (G := G) (V := V) (H := H) (rho := rho) (Phi := Phi) (e := e) (he := he)
    (Q := Q) (delta := delta) (hQ := hQ) (B := B) (hinner := hinner)
    (psi := psi) (hcov := hcov) (hQr := hQr) (hBr := hBr) (sigma := sigma)
    (p := pi) (hp := hpi) (S := S) (hE := hE) (nu := nu)
    (hSrho := hSrho) (hSQ := hSQ) (hB := hB)
  have ht (a : Ambient psi) : sigma (Representation.character (Ext) a) =
      (nu (QuotientGroup.mk' (normal psi) a) : ℂ) * Representation.character (Ext) a :=
    CyclicComplexCharacterReturnR20.character_return (Ext) sigma T
      (fun b => (nu (QuotientGroup.mk' (normal psi) b) : ℂ)) hT a
  refine ⟨T, hT, ht, ?_⟩
  exact (character_return_iff rho Phi e he pi Q delta hQ B hinner psi hcov hQr hBr
    hpi sigma (fun a => (nu (QuotientGroup.mk' (normal psi) a) : ℂ))).mpr ht

end Feit.HeckeOriginalComponentCharacterReturnR24
