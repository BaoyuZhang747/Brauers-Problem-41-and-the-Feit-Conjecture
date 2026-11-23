import Feit.CommutantIsotypicExtensionR25

/-! An exact named predicate for the actual canonical occurrence conclusion.
The predicate preserves all selected data and every response quantifier. -/
noncomputable section
namespace Feit.CommutantIsotypicConclusionR26
open Representation PrimitiveIdempotentR2 HeckeLocalCornerCorrectionR18
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
local instance responseInvPair (sigma : ℂ ≃+* ℂ) :
    RingHomInvPair sigma.toRingHom sigma.symm.toRingHom := RingHomInvPair.of_ringEquiv sigma
local instance responseInvPairSymm (sigma : ℂ ≃+* ℂ) :
    RingHomInvPair sigma.symm.toRingHom sigma.toRingHom := RingHomInvPair.of_ringEquiv_symm sigma

variable {G V U : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  (rho : Representation ℂ G V) (C : (Module.End ℂ V)ˣ)
  (hcomm : ∀ a : IntertwiningMap rho rho, Commute C.val a.toLinearMap)
  (psi : MulAut G) (hcov : ∀ g, C.val * rho g * C.inv = rho (psi g))
  (hpow : C ^ orderOf psi = 1)

local notation "H" => Module.End (MonoidAlgebra ℂ G) rho.asModule
local notation "Phi" => AlgEquiv.symm (IntertwiningMap.equivAlgEnd rho)
local notation "Comp" => HeckeCommutantIsotypicTransportR25.componentExtension
  rho (Phi) C hcomm psi hcov hpow

variable (tau : Representation ℂ G U)

/-- The exact occurrence-level conclusion of the canonical commutant theorem. -/
def ConstituentExtension : Prop :=
    ∃ (e : H) (he : IsIdempotentElem e),
      IsSimpleRing he.Corner ∧ (Phi) e = IsotypicCharacterProjectorR2.intertwiner tau rho ∧
      ∃ pi : he.Corner, IsPrimitive pi ∧
        ∃ t : Representation.Equiv tau ((Phi) pi.val).range.toRepresentation,
          let E := CyclicNormalEquivalenceTransportR24.extension psi
            ((Phi) pi.val).range.toRepresentation tau t
            (HeckeCommutantIsotypicTransportR25.primitiveExtension rho (Phi) C hcomm psi hcov hpow e he pi)
          IsIrreducible E ∧
          (∀ g, E (SemidirectProduct.inl g) = tau g) ∧
          (∀ x, (t (E (generatorElement psi) x) : V) = C.val (t x : V)) ∧
          (∀ a, Representation.character (k := ℂ) (V := LinearMap.range ((Phi) e).toLinearMap)
            ((Comp) e he) a = Feit.characterInnerProduct rho.character tau.character *
              Representation.character (k := ℂ) (V := U) E a) ∧
          ∀ (sigma : ℂ ≃+* ℂ) (S : V ≃ₛₗ[sigma.toRingHom] V),
            (∀ g x, S (rho g x) = rho g (S x)) →
            ∀ nu : Ambient psi ⧸ normal psi →* ℂˣ,
              (∀ x, S (C.val x) = (nu (generator psi) : ℂ) • C.val (S x)) →
              (∀ g, sigma (tau.character g) = tau.character g) →
              ∃ T : U ≃ₛₗ[sigma.toRingHom] U,
                (∀ a x, T (E a x) =
                  (nu (QuotientGroup.mk' (normal psi) a) : ℂ) • E a (T x)) ∧
                ∀ a, sigma (Representation.character (k := ℂ) (V := U) E a) =
                  (nu (QuotientGroup.mk' (normal psi) a) : ℂ) *
                    Representation.character (k := ℂ) (V := U) E a

/-- The actual canonical occurrence theorem proves this exact predicate. -/
theorem exists_constituent_extension [IsIrreducible tau]
    (hocc : Feit.characterInnerProduct rho.character tau.character ≠ 0) :
    ConstituentExtension rho C hcomm psi hcov hpow tau := by
  exact CommutantIsotypicExtensionR25.exists_constituent_extension
    rho C hcomm psi hcov hpow tau hocc

end Feit.CommutantIsotypicConclusionR26
