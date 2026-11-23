import Feit.HeckeLocalPrimitiveExtensionR18
import Feit.HeckeLocalCornerSemilinearR18

/-! The original response restricts through the actual selected projection.
The prescribed cyclic extension has the SAME quotient-character return.
Projection fixedness is explicit; no cross-corner fixedness or new extension
is inferred. The return proof itself does not require primitivity. -/

noncomputable section
namespace Feit.HeckeLocalPrimitiveReturnR18
open Representation CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open HeckeLocalCornerCorrectionR18 HeckeLocalCornerSemilinearR18

variable {K G V H : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Ring H] [Algebra K H]
  (rho : Representation K G V)
  (Phi : H ≃ₐ[K] IntertwiningMap rho rho)
  (e : H) (he : IsIdempotentElem e) (sigma : K ≃+* K)

local instance returnInvPair : RingHomInvPair sigma.toRingHom sigma.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv sigma
local instance returnInvPairSymm : RingHomInvPair sigma.symm.toRingHom sigma.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm sigma

variable (S : V ≃ₛₗ[sigma.toRingHom] V)
  (hE : ∀ x, S (Phi e x) = Phi e (S x))
  (p : he.Corner)
  (hP : ∀ x, S (Phi p.val x) = Phi p.val (S x))

include hP in
theorem projection_fixed (x : LinearMap.range (Phi e).toLinearMap) :
    response rho Phi e sigma S hE (cornerAction rho Phi e he p x) =
      cornerAction rho Phi e he p (response rho Phi e sigma S hE x) := by
  apply Subtype.ext
  change S (cornerAction rho Phi e he p x : V) =
    (cornerAction rho Phi e he p (response rho Phi e sigma S hE x) : V)
  rw [cornerAction_apply, cornerAction_apply, response_apply]
  exact hP (x : V)

/-- Restrict SAME S again; the inverse is the original inverse on both ranges. -/
def selectedResponse :
    LinearMap.range (cornerAction rho Phi e he p).toLinearMap ≃ₛₗ[sigma.toRingHom]
      LinearMap.range (cornerAction rho Phi e he p).toLinearMap :=
  SemilinearRangeRestrictionR2.restrictEquiv
    (cornerAction rho Phi e he p).toLinearMap sigma
    (response rho Phi e sigma S hE)
    (fun x => (projection_fixed rho Phi e he sigma S hE p hP x).symm)

theorem selectedResponse_apply
    (x : LinearMap.range (cornerAction rho Phi e he p).toLinearMap) :
    ((selectedResponse rho Phi e he sigma S hE p hP x).val : V) =
      S (x.val : V) := rfl

theorem selectedResponse_inv_apply
    (x : LinearMap.range (cornerAction rho Phi e he p).toLinearMap) :
    (((selectedResponse rho Phi e he sigma S hE p hP).symm x).val : V) =
      S.symm (x.val : V) := rfl

variable (Q : (Module.End K V)ˣ) (delta : H ≃ₐ[K] H)
  (hQ : ∀ a : H,
    Q.val * (Phi a).toLinearMap * Q.inv = (Phi (delta a)).toLinearMap)
  (B : he.Cornerˣ)
  (hinner : ∀ a : he.Corner, delta a.val = (B.val * a * B.inv).val)
  (psi : MulAut G)
  (hcov : ∀ g, Q.val * rho g * Q.inv = rho (psi g))
  (hQr : Q ^ orderOf psi = 1) (hBr : B ^ orderOf psi = 1)

local notation "Ext" =>
  HeckeLocalPrimitiveExtensionR18.extension rho Phi e he Q delta hQ B hinner
    psi hcov hQr hBr p
local notation "T" => selectedResponse rho Phi e he sigma S hE p hP

theorem extension_inl_return
    (hSrho : ∀ g x, S (rho g x) = rho g (S x)) (g : G)
    (x : LinearMap.range (cornerAction rho Phi e he p).toLinearMap) :
    (T) ((Ext) (SemidirectProduct.inl g) x) =
      (Ext) (SemidirectProduct.inl g) ((T) x) := by
  rw [HeckeLocalPrimitiveExtensionR18.extension_inl]
  apply Subtype.ext
  apply Subtype.ext
  exact hSrho g (x.val : V)

theorem extension_generator_return (nu : Ambient psi ⧸ normal psi →* Kˣ)
    (hSQ : ∀ x, S (Q.val x) = (nu (generator psi) : K) • Q.val (S x))
    (hB : ∀ x, S (Phi B.val.val x) = Phi B.val.val (S x))
    (x : LinearMap.range (cornerAction rho Phi e he p).toLinearMap) :
    (T) ((Ext) (generatorElement psi) x) =
      (nu (generator psi) : K) • (Ext) (generatorElement psi) ((T) x) := by
  apply Subtype.ext
  apply Subtype.ext
  change S (((Ext) (generatorElement psi) x).val : V) =
    (nu (generator psi) : K) •
      (((Ext) (generatorElement psi) ((T) x)).val : V)
  rw [HeckeLocalPrimitiveExtensionR18.extension_generator_apply,
    HeckeLocalPrimitiveExtensionR18.extension_generator_apply, selectedResponse_apply]
  have h := congrArg (fun y : LinearMap.range (Phi e).toLinearMap => (y : V))
    (correction_return rho Phi e he sigma S hE Q delta hQ B hinner
      (nu (generator psi) : K) hSQ hB x.val)
  change S ((correction rho Phi e he Q delta hQ B hinner).val
      x.val : V) =
    (nu (generator psi) : K) •
      ((correction rho Phi e he Q delta hQ B hinner).val
        (response rho Phi e sigma S hE
          x.val) : V) at h
  rw [correction_apply rho Phi e he Q delta hQ B hinner x.val,
    correction_apply rho Phi e he Q delta hQ B hinner
      (response rho Phi e sigma S hE x.val)] at h
  exact h.trans (congrArg (fun y : V =>
    (nu (generator psi) : K) • Q.val (Phi B.inv.val y))
    (response_apply rho Phi e sigma S hE x.val))

/-- One original quotient character controls the whole prescribed extension. -/
theorem extension_semilinear_return (nu : Ambient psi ⧸ normal psi →* Kˣ)
    (hSrho : ∀ g x, S (rho g x) = rho g (S x))
    (hSQ : ∀ x, S (Q.val x) = (nu (generator psi) : K) • Q.val (S x))
    (hB : ∀ x, S (Phi B.val.val x) = Phi B.val.val (S x))
    (a : Ambient psi)
    (x : LinearMap.range (cornerAction rho Phi e he p).toLinearMap) :
    (T) ((Ext) a x) =
      (nu (QuotientGroup.mk' (normal psi) a) : K) • (Ext) a ((T) x) := by
  apply PrescribedCyclicRepresentationR14.semilinear_return_of_generator
    (normal psi) (generatorElement psi) (generator_spans_top psi)
    sigma (T) nu (Ext) _ _ a x
  · intro n y
    obtain ⟨g, rfl⟩ := (normalEquiv psi).surjective n
    exact extension_inl_return rho Phi e he sigma S hE p hP
      Q delta hQ B hinner psi hcov hQr hBr hSrho g y
  · exact extension_generator_return rho Phi e he sigma S hE p hP
      Q delta hQ B hinner psi hcov hQr hBr nu hSQ hB

end Feit.HeckeLocalPrimitiveReturnR18
