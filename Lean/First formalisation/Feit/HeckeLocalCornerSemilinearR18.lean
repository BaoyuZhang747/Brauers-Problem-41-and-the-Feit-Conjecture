import Feit.HeckeLocalCornerCorrectionR18

/-! The SAME semilinear response restricts to the selected local component.
Actual fixedness of the selected idempotent and the selected B operator is
explicit. Correction retains the original scalar; no arbitrary K-valued
operator is asserted fixed and no cyclic extension is constructed here. -/

noncomputable section
namespace Feit.HeckeLocalCornerSemilinearR18
open HeckeLocalCornerCorrectionR18 HeckeBlockRangeCorrectionR14
open HeckeBlockCorrectionR14

variable {K G V H : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Semiring H] [Algebra K H]
  (rho : Representation K G V)
  (Phi : H ≃ₐ[K] Representation.IntertwiningMap rho rho)
  (e : H) (he : IsIdempotentElem e) (sigma : K ≃+* K)

local instance responseInvPair : RingHomInvPair sigma.toRingHom sigma.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv sigma
local instance responseInvPairSymm : RingHomInvPair sigma.symm.toRingHom sigma.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm sigma

variable (S : V ≃ₛₗ[sigma.toRingHom] V)
  (hE : ∀ x, S (Phi e x) = Phi e (S x))

/-- This is the original S, on the literal range of Phi(e). -/
def response : LinearMap.range (Phi e).toLinearMap ≃ₛₗ[sigma.toRingHom]
    LinearMap.range (Phi e).toLinearMap :=
  semilinearRange rho Phi.toAlgHom e sigma S hE

theorem response_apply (x : LinearMap.range (Phi e).toLinearMap) :
    (response rho Phi e sigma S hE x : V) = S (x : V) := rfl

theorem response_inv_apply (x : LinearMap.range (Phi e).toLinearMap) :
    ((response rho Phi e sigma S hE).symm x : V) = S.symm (x : V) := rfl

/-- Fixedness of the actual B operator descends through the actual corner action. -/
theorem localB_return (B : he.Cornerˣ)
    (hB : ∀ x, S (Phi B.val.val x) = Phi B.val.val (S x))
    (x : LinearMap.range (Phi e).toLinearMap) :
    response rho Phi e sigma S hE ((localB rho Phi e he B).val x) =
      (localB rho Phi e he B).val (response rho Phi e sigma S hE x) := by
  apply Subtype.ext
  change S (cornerAction rho Phi e he B.val x : V) =
    (cornerAction rho Phi e he B.val (response rho Phi e sigma S hE x) : V)
  rw [cornerAction_apply, cornerAction_apply, response_apply]
  exact hB (x : V)

variable (Q : (Module.End K V)ˣ) (delta : H ≃ₐ[K] H)
  (hQ : ∀ a : H,
    Q.val * (Phi a).toLinearMap * Q.inv = (Phi (delta a)).toLinearMap)
  (B : he.Cornerˣ)
  (hinner : ∀ a : he.Corner, delta a.val = (B.val * a * B.inv).val)

theorem restrictedQ_return (c : K)
    (hSQ : ∀ x, S (Q.val x) = c • Q.val (S x))
    (x : LinearMap.range (Phi e).toLinearMap) :
    response rho Phi e sigma S hE
        ((restrictedQ rho Phi e he Q delta hQ B hinner).val x) =
      c • (restrictedQ rho Phi e he Q delta hQ B hinner).val
        (response rho Phi e sigma S hE x) := by
  apply Subtype.ext
  change S (Q.val (x : V)) = c • Q.val (S (x : V))
  exact hSQ (x : V)

/-- The SAME c survives correction by the inverse of the SAME fixed B. -/
theorem correction_return (c : K)
    (hSQ : ∀ x, S (Q.val x) = c • Q.val (S x))
    (hB : ∀ x, S (Phi B.val.val x) = Phi B.val.val (S x))
    (x : LinearMap.range (Phi e).toLinearMap) :
    response rho Phi e sigma S hE
        ((correction rho Phi e he Q delta hQ B hinner).val x) =
      c • (correction rho Phi e he Q delta hQ B hinner).val
        (response rho Phi e sigma S hE x) := by
  exact corrected_semilinear_return (localRepresentation rho Phi e) (AlgHom.id K _)
    (restrictedQ rho Phi e he Q delta hQ B hinner) (localB rho Phi e he B)
    sigma.toRingHom (response rho Phi e sigma S hE).toLinearMap c
    (restrictedQ_return rho Phi e he sigma S hE Q delta hQ B hinner c hSQ)
    (localB_return rho Phi e he sigma S hE B hB) x

theorem response_group_return
    (hSrho : ∀ g x, S (rho g x) = rho g (S x)) (g : G)
    (x : LinearMap.range (Phi e).toLinearMap) :
    response rho Phi e sigma S hE (localRepresentation rho Phi e g x) =
      localRepresentation rho Phi e g (response rho Phi e sigma S hE x) := by
  apply Subtype.ext
  exact hSrho g (x : V)

end Feit.HeckeLocalCornerSemilinearR18
