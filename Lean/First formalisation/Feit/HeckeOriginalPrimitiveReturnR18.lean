import Feit.HeckeOriginalPrimitiveExtensionR18
import Feit.HeckeLocalPrimitiveReturnR18

/-! The same coefficient response acts on the literal original operator range.
The constructed range comparison intertwines it with the nested response, so
the already constructed cyclic extension retains the same quotient character.
No fixedness of a cross-corner or of arbitrary field coefficients is inferred. -/

noncomputable section
namespace Feit.HeckeOriginalPrimitiveReturnR18
open Representation CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open HeckeLocalCornerCorrectionR18 HeckeOriginalPrimitiveExtensionR18

variable {K G V H : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Ring H] [Algebra K H]
  (rho : Representation K G V)
  (Phi : H ≃ₐ[K] IntertwiningMap rho rho)
  (e : H) (he : IsIdempotentElem e) (sigma : K ≃+* K)

local instance originalInvPair : RingHomInvPair sigma.toRingHom sigma.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv sigma
local instance originalInvPairSymm : RingHomInvPair sigma.symm.toRingHom sigma.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm sigma

variable (S : V ≃ₛₗ[sigma.toRingHom] V)
  (p : he.Corner)
  (hP : ∀ x, S (Phi p.val x) = Phi p.val (S x))

/-- Restrict the original response directly to its original operator range. -/
def originalResponse : LinearMap.range (Phi p.val).toLinearMap ≃ₛₗ[sigma.toRingHom]
    LinearMap.range (Phi p.val).toLinearMap :=
  HeckeBlockRangeCorrectionR14.semilinearRange rho Phi.toAlgHom p.val sigma S hP

theorem originalResponse_apply (x : LinearMap.range (Phi p.val).toLinearMap) :
    (originalResponse rho Phi e he sigma S p hP x : V) = S (x : V) := rfl

theorem originalResponse_inv_apply (x : LinearMap.range (Phi p.val).toLinearMap) :
    ((originalResponse rho Phi e he sigma S p hP).symm x : V) = S.symm (x : V) := rfl

/-- The actual comparison is compatible because it preserves original values. -/
theorem response_compatible (hE : ∀ x, S (Phi e x) = Phi e (S x))
    (x : LinearMap.range (cornerAction rho Phi e he p).toLinearMap) :
    rangeEquiv rho Phi e he p
        (HeckeLocalPrimitiveReturnR18.selectedResponse rho Phi e he sigma S hE p hP x) =
      originalResponse rho Phi e he sigma S p hP (rangeEquiv rho Phi e he p x) := by
  apply Subtype.ext
  change (rangeEquiv rho Phi e he p
      (HeckeLocalPrimitiveReturnR18.selectedResponse rho Phi e he sigma S hE p hP x) : V) =
    S (rangeEquiv rho Phi e he p x : V)
  exact (rangeEquiv_apply rho Phi e he p _).trans
    ((HeckeLocalPrimitiveReturnR18.selectedResponse_apply rho Phi e he sigma S hE p hP x).trans
      (congrArg S (rangeEquiv_apply rho Phi e he p x)).symm)

variable (Q : (Module.End K V)ˣ) (delta : H ≃ₐ[K] H)
  (hQ : ∀ a : H,
    Q.val * (Phi a).toLinearMap * Q.inv = (Phi (delta a)).toLinearMap)
  (B : he.Cornerˣ)
  (hinner : ∀ a : he.Corner, delta a.val = (B.val * a * B.inv).val)
  (psi : MulAut G)
  (hcov : ∀ g, Q.val * rho g * Q.inv = rho (psi g))
  (hQr : Q ^ orderOf psi = 1) (hBr : B ^ orderOf psi = 1)

local notation "Ext" =>
  HeckeOriginalPrimitiveExtensionR18.extension rho Phi e he Q delta hQ B hinner
    psi hcov hQr hBr p
local notation "Nested" =>
  HeckeLocalPrimitiveExtensionR18.extension rho Phi e he Q delta hQ B hinner
    psi hcov hQr hBr p

/-- Transport the whole return through the constructed equivalence, with SAME nu. -/
theorem extension_semilinear_return
    (hE : ∀ x, S (Phi e x) = Phi e (S x))
    (nu : Ambient psi ⧸ normal psi →* Kˣ)
    (hSrho : ∀ g x, S (rho g x) = rho g (S x))
    (hSQ : ∀ x, S (Q.val x) = (nu (generator psi) : K) • Q.val (S x))
    (hB : ∀ x, S (Phi B.val.val x) = Phi B.val.val (S x))
    (a : Ambient psi) (x : LinearMap.range (Phi p.val).toLinearMap) :
    originalResponse rho Phi e he sigma S p hP ((Ext) a x) =
      (nu (QuotientGroup.mk' (normal psi) a) : K) •
        (Ext) a (originalResponse rho Phi e he sigma S p hP x) := by
  exact CyclicAmbientEquivalenceR14.same_return psi (Nested) (Ext)
    (extensionEquiv rho Phi e he Q delta hQ B hinner psi hcov hQr hBr p)
    sigma.toRingHom
    (HeckeLocalPrimitiveReturnR18.selectedResponse rho Phi e he sigma S hE p hP).toLinearMap
    (originalResponse rho Phi e he sigma S p hP).toLinearMap
    (fun g => (nu (QuotientGroup.mk' (normal psi) g) : K))
    (response_compatible rho Phi e he sigma S p hP hE)
    (HeckeLocalPrimitiveReturnR18.extension_semilinear_return rho Phi e he sigma S hE p hP
      Q delta hQ B hinner psi hcov hQr hBr nu hSrho hSQ hB)
    a x

end Feit.HeckeOriginalPrimitiveReturnR18
