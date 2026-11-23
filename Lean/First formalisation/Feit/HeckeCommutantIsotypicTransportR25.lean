import Feit.HeckeIsotypicMultiplicityR25
import Feit.HeckeOriginalComponentCopiesR24
import Feit.HeckeOriginalPrimitiveNormalR24
import Feit.CyclicNormalEquivalenceTransportR24
import Feit.CommutantCharacterFixedReturnR24
import Feit.OrdinaryMultiplicityMatrixR6
import Feit.CyclicComplexCharacterReturnR20

/-! Prescribed simple-corner extension and constituent transport at an abstract
realization of the full commutant. The same e/pi/t/C and quotient response
are retained. A separate occurrence constructor supplies canonical data before
every response; this helper selects no constituent data. -/
noncomputable section
namespace Feit.HeckeCommutantIsotypicTransportR25
open Representation PrimitiveIdempotentR2 HeckeLocalCornerCorrectionR18
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

variable {G V U H : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [Ring H] [Algebra ℂ H]
  (rho : Representation ℂ G V) (Phi : H ≃ₐ[ℂ] IntertwiningMap rho rho)
  (C : (Module.End ℂ V)ˣ)
  (hcomm : ∀ a : IntertwiningMap rho rho, Commute C.val a.toLinearMap)
  (psi : MulAut G) (hcov : ∀ g, C.val * rho g * C.inv = rho (psi g))
  (hpow : C ^ orderOf psi = 1)

local notation "delta" => (AlgEquiv.refl : (H) ≃ₐ[ℂ] (H))

include hcomm in
theorem identity_conjugation (a : H) :
    C.val * ((Phi) a).toLinearMap * C.inv = ((Phi) ((delta) a)).toLinearMap := by
  change C.val * ((Phi) a).toLinearMap * C.inv = ((Phi) a).toLinearMap
  calc
    _ = (((Phi) a).toLinearMap * C.val) * C.inv := congrArg
      (fun f : Module.End ℂ V => f * C.inv) (hcomm ((Phi) a)).eq
    _ = ((Phi) a).toLinearMap := by rw [mul_assoc, C.val_inv, mul_one]

theorem identity_inner (e : H) (he : IsIdempotentElem e) (a : he.Corner) :
    (delta) a.val = ((1 : he.Cornerˣ).val * a * (1 : he.Cornerˣ).inv).val := by
  change a.val = (1 * a * 1 : he.Corner).val
  rw [one_mul, mul_one]

local notation "hQ" => identity_conjugation rho Phi C hcomm
local notation "inner" => identity_inner (H := H)

/-- The prescribed primitive extension is the existing original-range one. -/
def primitiveExtension (e : H) (he : IsIdempotentElem e) (pi : he.Corner) :
    Representation ℂ (Ambient psi) (LinearMap.range ((Phi) pi.val).toLinearMap) :=
  HeckeOriginalPrimitiveExtensionR18.extension rho (Phi) e he C (delta) (hQ)
    1 ((inner) e he) psi hcov hpow (one_pow (orderOf psi)) pi

/-- The full component uses the identical operator and unit corner correction. -/
def componentExtension (e : H) (he : IsIdempotentElem e) :
    Representation ℂ (Ambient psi) (LinearMap.range ((Phi) e).toLinearMap) :=
  representation (K := ℂ) (V := LinearMap.range ((Phi) e).toLinearMap) psi
    (localRepresentation rho (Phi) e)
    (correction rho (Phi) e he C (delta) (hQ) 1 ((inner) e he))
    (correction_covariance rho (Phi) e he C (delta) (hQ) 1 ((inner) e he)
      psi.toMonoidHom hcov)
    (correction_pow rho (Phi) e he C (delta) (hQ) 1 ((inner) e he)
      (orderOf psi) hpow (one_pow (orderOf psi)))

local notation "Ext" => primitiveExtension rho Phi C hcomm psi hcov hpow
local notation "Comp" => componentExtension rho Phi C hcomm psi hcov hpow

theorem primitive_inl (e : H) (he : IsIdempotentElem e) (pi : he.Corner) (g : G) :
    (Ext) e he pi (SemidirectProduct.inl g) = ((Phi) pi.val).range.toRepresentation g :=
  HeckeOriginalPrimitiveExtensionR18.extension_inl rho (Phi) e he C (delta) (hQ)
    1 ((inner) e he) psi hcov hpow (one_pow (orderOf psi)) pi g

theorem primitive_generator (e : H) (he : IsIdempotentElem e) (pi : he.Corner)
    (x : LinearMap.range ((Phi) pi.val).toLinearMap) :
    ((Ext) e he pi (generatorElement psi) x : V) = C.val (x : V) := by
  obtain ⟨v, hv⟩ := x.property
  have hs := (HeckeCornerOriginalRangeR18.image_support rho (Phi) e he pi).1
  have ht := congrArg (fun a : IntertwiningMap rho rho => a v) hs
  change (Phi) e ((Phi) pi.val v) = (Phi) pi.val v at ht
  change (Phi) pi.val v = (x : V) at hv
  have hefix : (Phi) e (x : V) = (x : V) := hv ▸ ht
  have h := HeckeOriginalPrimitiveExtensionR18.extension_generator_apply
    rho (Phi) e he C (delta) (hQ) 1 ((inner) e he) psi hcov hpow
      (one_pow (orderOf psi)) pi x
  change ((Ext) e he pi (generatorElement psi) x : V) = C.val ((Phi) e (x : V)) at h
  exact h.trans (congrArg C.val hefix)

variable (tau : Representation ℂ G U) [IsIrreducible tau]
  (e : H) (he : IsIdempotentElem e) (pi : he.Corner)

local notation "Normal" => Subrepresentation.toRepresentation
  (IntertwiningMap.range rho rho ((Phi) (Subtype.val pi)))

/-- Transport through the one already selected normal equivalence. -/
def namedExtension (tau : Representation ℂ G U)
    (e : H)
    (he : IsIdempotentElem e) (pi : he.Corner)
    (t : Representation.Equiv tau
      (Phi pi.val).range.toRepresentation) :
    Representation ℂ (Ambient psi) U :=
  CyclicNormalEquivalenceTransportR24.extension psi
    (Phi pi.val).range.toRepresentation
    tau t (primitiveExtension rho Phi C hcomm psi hcov hpow e he pi)

local notation "Named" => CyclicNormalEquivalenceTransportR24.extension psi (Normal) tau

theorem named_inl (t : Representation.Equiv tau (Normal)) (g : G) :
    (Named) t ((Ext) e he pi) (SemidirectProduct.inl g) = tau g :=
  CyclicNormalEquivalenceTransportR24.extension_inl psi (Normal) tau t ((Ext) e he pi)
    (primitive_inl rho Phi C hcomm psi hcov hpow e he pi) g

theorem named_generator (t : Representation.Equiv tau (Normal)) (x : U) :
    (t ((Named) t ((Ext) e he pi) (generatorElement psi) x) : V) = C.val (t x : V) := by
  exact (congrArg (fun y : LinearMap.range ((Phi) pi.val).toLinearMap => (y : V))
    (t.apply_symm_apply ((Ext) e he pi (generatorElement psi) (t x)))).trans
      (primitive_generator rho Phi C hcomm psi hcov hpow e he pi (t x))

theorem named_irreducible (hpi : IsPrimitive pi)
    (t : Representation.Equiv tau (Normal)) : IsIrreducible ((Named) t ((Ext) e he pi)) := by
  letI : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have hExtIrr : IsIrreducible ((Ext) e he pi) :=
    HeckeOriginalPrimitiveExtensionR18.extension_irreducible rho (Phi) e he C (delta) (hQ)
      1 ((inner) e he) psi hcov hpow (one_pow (orderOf psi)) pi hpi
  exact @CyclicNormalEquivalenceTransportR24.extension_irreducible
    ℂ G (LinearMap.range ((Phi) pi.val).toLinearMap) U _ _ _ _ _ _
    psi (Normal) tau t ((Ext) e he pi) hExtIrr

theorem named_character (t : Representation.Equiv tau (Normal)) (a : Ambient psi) :
    Representation.character (k := ℂ) (V := U) ((Named) t ((Ext) e he pi)) a =
      Representation.character (k := ℂ) (V := LinearMap.range ((Phi) pi.val).toLinearMap)
        ((Ext) e he pi) a := by
  exact (congrFun (Representation.char_iso
    (CyclicNormalEquivalenceTransportR24.extensionEquiv psi (Normal) tau t
      ((Ext) e he pi))) a).symm

include hcomm hcov hpow in
/-- The literal manuscript multiplicity is derived from the same chosen t. -/
theorem component_character [IsSimpleRing he.Corner] (hpi : IsPrimitive pi)
    (hprojector : (Phi) e = IsotypicCharacterProjectorR2.intertwiner tau rho)
    (t : Representation.Equiv tau (Normal)) (a : Ambient psi) :
    Representation.character (k := ℂ) (V := LinearMap.range ((Phi) e).toLinearMap) ((Comp) e he) a =
      Feit.characterInnerProduct rho.character tau.character *
        Representation.character (k := ℂ) (V := U) ((Named) t ((Ext) e he pi)) a := by
  have hm := HeckeIsotypicMultiplicityR25.pairing_eq_multiplicity
    rho (Phi) tau e hprojector he pi t
  have hc := HeckeOriginalComponentCopiesR24.character_eq_finrank_multiple
    rho (Phi) e he pi C (delta) (hQ) 1 ((inner) e he) psi hcov hpow
      (one_pow (orderOf psi)) hpi a
  exact hc.trans (by
    rw [← hm, Feit.characterInnerProduct_comm rho.character tau.character,
      named_character rho Phi C hcomm psi hcov hpow tau e he pi t a]
    rfl)

local instance responseInvPair (sigma : ℂ ≃+* ℂ) :
    RingHomInvPair sigma.toRingHom sigma.symm.toRingHom := RingHomInvPair.of_ringEquiv sigma
local instance responseInvPairSymm (sigma : ℂ ≃+* ℂ) :
    RingHomInvPair sigma.symm.toRingHom sigma.toRingHom := RingHomInvPair.of_ringEquiv_symm sigma

/-- The same normal equivalence and prescribed nu return the named extension.
No component or primitive is required to be fixed by the ambient response. -/
theorem exists_named_return [IsSimpleRing he.Corner] (hpi : IsPrimitive pi)
    (t : Representation.Equiv tau (Normal)) (sigma : ℂ ≃+* ℂ)
    (S : V ≃ₛₗ[sigma.toRingHom] V)
    (hSrho : ∀ g x, S (rho g x) = rho g (S x))
    (nu : Ambient psi ⧸ normal psi →* ℂˣ)
    (hSC : ∀ x, S (C.val x) = (nu (generator psi) : ℂ) • C.val (S x))
    (hchar : ∀ g, sigma (tau.character g) = tau.character g) :
    ∃ T : U ≃ₛₗ[sigma.toRingHom] U,
      (∀ a x, T ((Named) t ((Ext) e he pi) a x) =
        (nu (QuotientGroup.mk' (normal psi) a) : ℂ) • (Named) t ((Ext) e he pi) a (T x)) ∧
      ∀ a, sigma (Representation.character (k := ℂ) (V := U) ((Named) t ((Ext) e he pi)) a) =
        (nu (QuotientGroup.mk' (normal psi) a) : ℂ) *
          Representation.character (k := ℂ) (V := U) ((Named) t ((Ext) e he pi)) a := by
  have hp0 : IsIdempotentElem pi.val :=
    congrArg (fun a : he.Corner => a.val) hpi.idempotent
  have hp : IsIdempotentElem ((Phi) pi.val) :=
    RepresentationIdempotentCornerR2.mapped_idempotent (Phi).toRingEquiv pi.val hp0
  have hi := HeckeOriginalPrimitiveNormalR24.range_irreducible rho (Phi) e he pi hpi
  have hnchar : ∀ g, sigma ((Normal).character g) = (Normal).character g := by
    intro g
    have ht := congrFun (Representation.char_iso t) g
    rw [← ht]
    exact hchar g
  obtain ⟨T0, hT0⟩ := CommutantCharacterFixedReturnR24.exists_semilinear_return
    (rho := rho) (C := C) (hcomm := hcomm) (psi := psi)
    (p := (Phi) pi.val) (hp := hp) (hirr := hi) (E := (Ext) e he pi)
    (hN := primitive_inl rho Phi C hcomm psi hcov hpow e he pi)
    (hgen := primitive_generator rho Phi C hcomm psi hcov hpow e he pi)
    (sigma := sigma) (S := S) (hSrho := hSrho) (nu := nu) (hSC := hSC) (hchar := hnchar)
  let T := CyclicNormalEquivalenceTransportR24.response (Normal) tau t sigma T0
  have hT := CyclicNormalEquivalenceTransportR24.same_return psi (Normal) tau t
    ((Ext) e he pi) sigma T0 (fun a => (nu (QuotientGroup.mk' (normal psi) a) : ℂ)) hT0
  refine ⟨T, hT, ?_⟩
  intro a
  exact CyclicComplexCharacterReturnR20.character_return ((Named) t ((Ext) e he pi)) sigma T
    (fun b => (nu (QuotientGroup.mk' (normal psi) b) : ℂ)) hT a

end Feit.HeckeCommutantIsotypicTransportR25
