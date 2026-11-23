import Feit.CommutantIsotypicConclusionR26

/-! Expose the already constructed constituent extension as a named existential
witness, preserving its exact defining equation and every response property. -/
noncomputable section
namespace Feit.CommutantNamedExistenceR28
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

/-- Exact existential packaging of the accepted canonical occurrence theorem. -/
theorem exists_named_extension [IsIrreducible tau]
    (hocc : Feit.characterInnerProduct rho.character tau.character ≠ 0) :
    ∃ (e : H) (he : IsIdempotentElem e),
      IsSimpleRing he.Corner ∧ (Phi) e = IsotypicCharacterProjectorR2.intertwiner tau rho ∧
      ∃ pi : he.Corner, IsPrimitive pi ∧
        ∃ t : Representation.Equiv tau ((Phi) pi.val).range.toRepresentation,
          ∃ E : Representation ℂ (Ambient psi) U,
          E = CyclicNormalEquivalenceTransportR24.extension psi
            ((Phi) pi.val).range.toRepresentation tau t
            (HeckeCommutantIsotypicTransportR25.primitiveExtension rho (Phi) C hcomm psi hcov hpow e he pi) ∧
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
                    Representation.character (k := ℂ) (V := U) E a := by
  have hdata := CommutantIsotypicConclusionR26.exists_constituent_extension
    rho C hcomm psi hcov hpow tau hocc
  unfold CommutantIsotypicConclusionR26.ConstituentExtension at hdata
  obtain ⟨e, he, hs, hp, pi, hpi, t, hEirr, hEinl, hgen, hcomponent, hreturn⟩ := hdata
  exact ⟨e, he, hs, hp, pi, hpi, t, _, rfl, hEirr, hEinl, hgen, hcomponent, hreturn⟩

end Feit.CommutantNamedExistenceR28
