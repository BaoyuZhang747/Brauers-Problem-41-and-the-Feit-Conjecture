import Feit.HeckeLocalCornerCorrectionR18
import Feit.CommutantRangeExtensionR18

/-! The selected component correction gives cyclic extensions of its actual
primitive ranges. Every local commutant, centrality, covariance and period
obligation is derived from the SAME ambient Phi/e/Q and component unit B.
The nested range retains its literal inclusion into the original carrier. -/

noncomputable section
namespace Feit.HeckeLocalPrimitiveExtensionR18
open Representation PrimitiveIdempotentR2 CyclicAutomorphismAmbient
open CyclicAutomorphismRepresentationR14
open HeckeLocalCornerCorrectionR18

variable {K G V H : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Ring H] [Algebra K H]
  (rho : Representation K G V)
  (Phi : H ≃ₐ[K] IntertwiningMap rho rho)
  (e : H) (he : IsIdempotentElem e)
  (Q : (Module.End K V)ˣ) (delta : H ≃ₐ[K] H)
  (hQ : ∀ a : H,
    Q.val * (Phi a).toLinearMap * Q.inv = (Phi (delta a)).toLinearMap)
  (B : he.Cornerˣ)
  (hinner : ∀ a : he.Corner, delta a.val = (B.val * a * B.inv).val)
  (psi : MulAut G)
  (hcov : ∀ g, Q.val * rho g * Q.inv = rho (psi g))
  (hQr : Q ^ orderOf psi = 1) (hBr : B ^ orderOf psi = 1)

local notation "R" => localRepresentation rho Phi e
local notation "A" => cornerAction rho Phi e he
local notation "D" => correction rho Phi e he Q delta hQ B hinner
local notation "hc" => correction_commutes rho Phi e he Q delta hQ B hinner
local notation "hv" =>
  correction_covariance rho Phi e he Q delta hQ B hinner psi.toMonoidHom hcov
local notation "hr" =>
  correction_pow rho Phi e he Q delta hQ B hinner (orderOf psi) hQr hBr

/-- The prescribed cyclic extension on the literal range inside the component. -/
def extension (p : he.Corner) :
    Representation K (Ambient psi) (LinearMap.range ((A) p).toLinearMap) :=
  CommutantRangeExtensionR18.extension (R) (D) (hc) psi (hv) (hr) ((A) p)

local notation "Ext" => extension rho Phi e he Q delta hQ B hinner psi hcov hQr hBr

theorem extension_inl (p : he.Corner) (g : G) :
    (Ext) p (SemidirectProduct.inl g) = ((A) p).range.toRepresentation g :=
  CommutantRangeExtensionR18.extension_inl (R) (D) (hc) psi (hv) (hr) ((A) p) g

/-- Double inclusion gives the original Q and original supported inverse B. -/
theorem extension_generator_apply (p : he.Corner)
    (x : LinearMap.range ((A) p).toLinearMap) :
    (((Ext) p (generatorElement psi) x).val : V) =
      Q.val (Phi B.inv.val (x.val : V)) := by
  have hx := CommutantRangeExtensionR18.extension_generator_apply
    (R) (D) (hc) psi (hv) (hr) ((A) p) x
  exact (congrArg (fun y : LinearMap.range (Phi e).toLinearMap => (y : V)) hx).trans
    (correction_apply rho Phi e he Q delta hQ B hinner
      x.val)

/-- At the actual primitive projection, retain its literal original value. -/
theorem extension_generator_projected (p : he.Corner)
    (x : LinearMap.range (Phi e).toLinearMap) :
    (((Ext) p (generatorElement psi)
      (⟨(A) p x, x, rfl⟩ : LinearMap.range ((A) p).toLinearMap)).val : V) =
      Q.val (Phi B.inv.val (Phi p.val (x : V))) := by
  exact (extension_generator_apply rho Phi e he Q delta hQ B hinner
    psi hcov hQr hBr p ⟨(A) p x, x, rfl⟩).trans
      (congrArg (fun y : V => Q.val (Phi B.inv.val y))
        (cornerAction_apply rho Phi e he p x))

variable [Finite G] [NeZero (Nat.card G : K)]

/-- Primitivity supplies irreducibility through the derived full local commutant. -/
theorem extension_irreducible (p : he.Corner) (hp : IsPrimitive p) :
    Representation.IsIrreducible ((Ext) p) :=
  CommutantRangeExtensionR18.primitive_extension_irreducible
    (R) (D) (hc) psi (hv) (hr) (A) p hp

variable [IsSimpleRing he.Corner]

/-- Copies in this same simple component have equivalent prescribed extensions. -/
theorem exists_copy_equivalence (p q : he.Corner)
    (hp : IsPrimitive p) (hq : IsPrimitive q) :
    ∃ u : he.Corner, q * u * p ≠ 0 ∧
      ∃ t : Representation.Equiv ((Ext) p) ((Ext) q),
        ∀ x, ((t x).val : V) =
          Phi q.val (Phi u.val (x.val : V)) := by
  obtain ⟨u, hu, t, ht⟩ :=
    CommutantRangeExtensionR18.exists_copy_equivalence
      (R) (D) (hc) psi (hv) (hr) (A) p q hp hq
  refine ⟨u, hu, t, ?_⟩
  intro x
  exact (congrArg (fun y : LinearMap.range (Phi e).toLinearMap => (y : V))
    (ht x)).trans
      ((cornerAction_apply rho Phi e he q
        ((A) u x.val)).trans
        (congrArg (Phi q.val) (cornerAction_apply rho Phi e he u x.val)))

end Feit.HeckeLocalPrimitiveExtensionR18
