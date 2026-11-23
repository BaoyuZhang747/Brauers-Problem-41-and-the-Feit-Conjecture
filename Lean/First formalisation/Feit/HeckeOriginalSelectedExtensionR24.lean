import Feit.HeckeOriginalSelectedConstituentR24
import Feit.CyclicNormalEquivalenceTransportR24

/-! Attach the already prescribed primitive extension to a named irreducible
constituent with an actual occurrence in the SAME component. Its comparison
is chosen once before all coefficient responses. The quotient line is copied
literally; no primitive, extension, realization or response is selected again. -/
noncomputable section
namespace Feit.HeckeOriginalSelectedExtensionR24
open Representation PrimitiveIdempotentR2 CyclicAutomorphismAmbient
open CyclicAutomorphismRepresentationR14
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K G V U H : Type*} [Field K] [Group G] [Finite G]
  [NeZero (Nat.card G : K)] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U] [Ring H] [Algebra K H]
  (rho : Representation K G V) (Phi : H ≃ₐ[K] IntertwiningMap rho rho)
  (e : H) (he : IsIdempotentElem e) [IsSimpleRing he.Corner]
  (Q : (Module.End K V)ˣ) (delta : H ≃ₐ[K] H)
  (hQ : ∀ a : H, Q.val * (Phi a).toLinearMap * Q.inv = (Phi (delta a)).toLinearMap)
  (B : he.Cornerˣ)
  (hinner : ∀ a : he.Corner, delta a.val = (B.val * a * B.inv).val)
  (psi : MulAut G) (hcov : ∀ g, Q.val * rho g * Q.inv = rho (psi g))
  (hQr : Q ^ orderOf psi = 1) (hBr : B ^ orderOf psi = 1)
  (pi : he.Corner) (hpi : IsPrimitive pi)
  (tau : Representation K G U) [IsIrreducible tau]
  (f : IntertwiningMap tau rho) (hf : f ≠ 0)
  (hsupport : ∀ x, Phi e (f x) = f x)

local notation "Normal" => Subrepresentation.toRepresentation
  (IntertwiningMap.range rho rho (Phi (Subtype.val pi)))
local notation "Ext" => HeckeOriginalPrimitiveExtensionR18.extension
  rho Phi e he Q delta hQ B hinner psi hcov hQr hBr pi
local notation "Named" => CyclicNormalEquivalenceTransportR24.extension psi (Normal) tau

include hpi hf hsupport in
/-- The existing original normal occurrence determines a fixed carrier
comparison before all sigma/nu/S. The last implication consumes any actual
primitive response and retains that very nu; it supplies no return premise
to the earlier original positive-transport theorem. -/
theorem exists_selected_extension :
    ∃ a : he.Corner, ∃ t : Representation.Equiv tau (Normal),
      (∀ x, (t x : V) = Phi pi.val (Phi a.val (f x))) ∧
      IsIrreducible ((Named) t (Ext)) ∧
      (∀ g, (Named) t (Ext) (SemidirectProduct.inl g) = tau g) ∧
      (∀ x, (t ((Named) t (Ext) (generatorElement psi) x) : V) =
        Q.val (Phi B.inv.val (t x : V))) ∧
      ∀ (sigma : K ≃+* K) (nu : Ambient psi ⧸ normal psi →* Kˣ)
        (S : LinearMap.range (Phi pi.val).toLinearMap ≃ₛₗ[(RingHomClass.toRingHom sigma)]
          LinearMap.range (Phi pi.val).toLinearMap),
        (∀ b x, S ((Ext) b x) = (nu (QuotientGroup.mk' (normal psi) b) : K) •
          (Ext) b (S x)) →
        ∃ T : U ≃ₛₗ[(RingHomClass.toRingHom sigma)] U,
          ∀ b x, T ((Named) t (Ext) b x) =
            (nu (QuotientGroup.mk' (normal psi) b) : K) • (Named) t (Ext) b (T x) := by
  obtain ⟨a, t, ht⟩ := HeckeOriginalSelectedConstituentR24.exists_equiv_selected_primitive
    rho Phi e he pi hpi tau f hf hsupport
  have hExtIrr : IsIrreducible (Ext) := HeckeOriginalPrimitiveExtensionR18.extension_irreducible
    rho Phi e he Q delta hQ B hinner psi hcov hQr hBr pi hpi
  refine ⟨a, t, ht,
    (@CyclicNormalEquivalenceTransportR24.extension_irreducible
      K G (LinearMap.range (Phi pi.val).toLinearMap) U _ _ _ _ _ _
      psi (Normal) tau t (Ext) hExtIrr),
    ?_, ?_, ?_⟩
  · exact CyclicNormalEquivalenceTransportR24.extension_inl psi (Normal) tau t (Ext)
      (HeckeOriginalPrimitiveExtensionR18.extension_inl
        rho Phi e he Q delta hQ B hinner psi hcov hQr hBr pi)
  · intro x
    have hcancel := t.apply_symm_apply ((Ext) (generatorElement psi) (t x))
    exact (congrArg (fun y : LinearMap.range (Phi pi.val).toLinearMap => (y : V))
      hcancel).trans (HeckeOriginalPrimitiveExtensionR18.extension_generator_apply
        rho Phi e he Q delta hQ B hinner psi hcov hQr hBr pi (t x))
  · intro sigma nu S hS
    refine ⟨CyclicNormalEquivalenceTransportR24.response (Normal) tau t sigma S, ?_⟩
    exact CyclicNormalEquivalenceTransportR24.same_return psi (Normal) tau t (Ext) sigma
      S (fun b => (nu (QuotientGroup.mk' (normal psi) b) : K)) hS

end Feit.HeckeOriginalSelectedExtensionR24
