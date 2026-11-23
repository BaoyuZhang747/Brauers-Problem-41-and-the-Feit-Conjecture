import Feit.HeckeOriginalPrimitiveExtensionR18
import Feit.HeckeLocalCornerSemilinearR18
import Feit.CommutantPrimitiveSemilinearReturnR24

/-! The prescribed original primitive extension is fixed before the coefficient
response. Only the component identity and its correction B are fixed; the
primitive p may move. Equivalent copies yield the same quotient-character return. -/

noncomputable section
namespace Feit.HeckeOriginalPrimitiveMovingReturnR24
open Representation PrimitiveIdempotentR2 CyclicAutomorphismAmbient
open CyclicAutomorphismRepresentationR14 HeckeLocalCornerCorrectionR18

variable {G V H : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
  [Ring H] [Algebra ℂ H]
  (rho : Representation ℂ G V)
  (Phi : H ≃ₐ[ℂ] IntertwiningMap rho rho)
  (e : H) (he : IsIdempotentElem e) [IsSimpleRing he.Corner]
  (Q : (Module.End ℂ V)ˣ) (delta : H ≃ₐ[ℂ] H)
  (hQ : ∀ a : H,
    Q.val * (Phi a).toLinearMap * Q.inv = (Phi (delta a)).toLinearMap)
  (B : he.Cornerˣ)
  (hinner : ∀ a : he.Corner, delta a.val = (B.val * a * B.inv).val)
  (psi : MulAut G)
  (hcov : ∀ g, Q.val * rho g * Q.inv = rho (psi g))
  (hQr : Q ^ orderOf psi = 1) (hBr : B ^ orderOf psi = 1)

local notation "Ext" => HeckeOriginalPrimitiveExtensionR18.extension
  rho Phi e he Q delta hQ B hinner psi hcov hQr hBr
local notation "Nested" => HeckeLocalPrimitiveExtensionR18.extension
  rho Phi e he Q delta hQ B hinner psi hcov hQr hBr

variable (sigma : ℂ ≃+* ℂ)
local instance : RingHomInvPair sigma.toRingHom sigma.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv sigma
local instance : RingHomInvPair sigma.symm.toRingHom sigma.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm sigma

/-- No fixedness hypothesis on the arbitrary primitive p is required. -/
theorem exists_semilinear_return (p : he.Corner) (hp : IsPrimitive p)
    (S : V ≃ₛₗ[sigma.toRingHom] V)
    (hE : ∀ x, S (Phi e x) = Phi e (S x))
    (nu : Ambient psi ⧸ normal psi →* ℂˣ)
    (hSrho : ∀ g x, S (rho g x) = rho g (S x))
    (hSQ : ∀ x, S (Q.val x) = (nu (generator psi) : ℂ) • Q.val (S x))
    (hB : ∀ x, S (Phi B.val.val x) = Phi B.val.val (S x)) :
    ∃ T : LinearMap.range (Phi p.val).toLinearMap ≃ₛₗ[sigma.toRingHom]
        LinearMap.range (Phi p.val).toLinearMap,
      ∀ a x, T ((Ext) p a x) =
        (nu (QuotientGroup.mk' (normal psi) a) : ℂ) • (Ext) p a (T x) := by
  obtain ⟨T, hT⟩ := CommutantPrimitiveSemilinearReturnR24.exists_semilinear_return sigma
    (localRepresentation rho Phi e) (cornerAction rho Phi e he)
    (correction rho Phi e he Q delta hQ B hinner)
    (correction_commutes rho Phi e he Q delta hQ B hinner) psi
    (correction_covariance rho Phi e he Q delta hQ B hinner psi.toMonoidHom hcov)
    (correction_pow rho Phi e he Q delta hQ B hinner (orderOf psi) hQr hBr)
    p hp (HeckeLocalCornerSemilinearR18.response rho Phi e sigma S hE)
    (HeckeLocalCornerSemilinearR18.response_group_return rho Phi e sigma S hE hSrho)
    nu (HeckeLocalCornerSemilinearR18.correction_return rho Phi e he sigma S hE
      Q delta hQ B hinner (nu (generator psi) : ℂ) hSQ hB)
  let v := HeckeOriginalPrimitiveExtensionR18.extensionEquiv
    rho Phi e he Q delta hQ B hinner psi hcov hQr hBr p
  let U := v.toLinearEquiv.symm.trans (T.trans v.toLinearEquiv)
  have hcompat (x : LinearMap.range (cornerAction rho Phi e he p).toLinearMap) :
      v (T x) = U (v x) := by
    exact (congrArg (fun y => v (T y)) (v.toLinearEquiv.symm_apply_apply x)).symm
  refine ⟨U, ?_⟩
  exact CyclicAmbientEquivalenceR14.same_return psi ((Nested) p) ((Ext) p) v
    sigma.toRingHom T.toLinearMap U.toLinearMap
    (fun a => (nu (QuotientGroup.mk' (normal psi) a) : ℂ)) hcompat hT

end Feit.HeckeOriginalPrimitiveMovingReturnR24
