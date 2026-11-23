import Feit.HeckeCommutantIsotypicTransportR25

/-! Canonical original commutant specialization. The algebra and realization are
constructed internally, and all constituent data precede every response. -/
noncomputable section
namespace Feit.CommutantIsotypicExtensionR25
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

variable (tau : Representation ℂ G U) [IsIrreducible tau]

/-- All choices precede every coefficient response; no component or normal
equivalence is an input to this occurrence-level conclusion. -/
theorem exists_constituent_extension
    (hocc : Feit.characterInnerProduct rho.character tau.character ≠ 0) :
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
                    Representation.character (k := ℂ) (V := U) E a := by
  obtain ⟨e, he, hs, hprojector, pi, hpi, f, hf, a, t, ht, hm⟩ :=
    HeckeIsotypicMultiplicityR25.exists_isotypic_multiplicity rho (Phi) tau
      (by rwa [Feit.characterInnerProduct_comm] at hocc)
  letI : IsSimpleRing he.Corner := hs
  refine ⟨e, he, hs, hprojector, pi, hpi, t,
    HeckeCommutantIsotypicTransportR25.named_irreducible rho (Phi) C hcomm psi hcov hpow tau e he pi hpi t,
    HeckeCommutantIsotypicTransportR25.named_inl rho (Phi) C hcomm psi hcov hpow tau e he pi t,
    HeckeCommutantIsotypicTransportR25.named_generator rho (Phi) C hcomm psi hcov hpow tau e he pi t,
    HeckeCommutantIsotypicTransportR25.component_character rho (Phi) C hcomm psi hcov hpow tau e he pi hpi hprojector t, ?_⟩
  intro sigma S hSrho nu hSC hchar
  exact HeckeCommutantIsotypicTransportR25.exists_named_return rho (Phi) C hcomm psi hcov hpow tau e he pi hpi t
    sigma S hSrho nu hSC hchar

end Feit.CommutantIsotypicExtensionR25
