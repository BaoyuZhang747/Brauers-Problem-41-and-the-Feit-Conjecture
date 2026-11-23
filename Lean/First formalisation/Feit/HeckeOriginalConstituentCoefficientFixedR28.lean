import Feit.HeckeIsotypicMultiplicityR25
import Feit.HeckeOriginalComponentCopiesR24
import Feit.HeckeLocalCornerSemilinearR18
import Feit.SemilinearCharacterTransportR22

/-! Fixedness of the actual isotypic projector recovers the SAME constituent
character. Its component character is derived from the existing normal simple
corner and literal range comparison. No character fixedness, multiplicity
formula, representation field of definition, or new splitting input is assumed. -/
noncomputable section
namespace Feit.HeckeOriginalConstituentCoefficientFixedR28
open Representation PrimitiveIdempotentR2 HeckeLocalCornerCorrectionR18

variable {G V U H : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [Ring H] [Algebra ℂ H]
  (rho : Representation ℂ G V) (Phi : H ≃ₐ[ℂ] IntertwiningMap rho rho)
  (tau : Representation ℂ G U) [IsIrreducible tau]
  (e : H) (he : IsIdempotentElem e) [hs : IsSimpleRing he.Corner]
  (hprojector : Phi e = IsotypicCharacterProjectorR2.intertwiner tau rho)

include hprojector hs in
theorem component_character (pi : he.Corner) (hpi : IsPrimitive pi)
    (t : Representation.Equiv tau (Phi pi.val).range.toRepresentation) (g : G) :
    (localRepresentation rho Phi e).character g =
      Feit.characterInnerProduct tau.character rho.character * tau.character g := by
  have hm := congrFun (SimpleCommutantCyclicEvaluationR24.character_eq_finrank_multiple
    (localRepresentation rho Phi e) (cornerAction rho Phi e he) pi hpi) g
  have hn := (congrArg (fun n : ℕ => (n : ℂ))
    (HeckeOriginalComponentCopiesR24.multiplicityEquiv rho Phi e he pi).finrank_eq.symm).trans
      (HeckeIsotypicMultiplicityR25.pairing_eq_multiplicity
        rho Phi tau e hprojector he pi t).symm
  have ht := congrFun (Representation.char_iso
    ((HeckeOriginalPrimitiveExtensionR18.rangeEquiv rho Phi e he pi).trans t.symm)) g
  exact hm.trans (congrArg₂ (fun a b : ℂ => a * b) hn ht)

local instance responseInvPair (sigma : ℂ ≃+* ℂ) :
    RingHomInvPair sigma.toRingHom sigma.symm.toRingHom := RingHomInvPair.of_ringEquiv sigma
local instance responseInvPairSymm (sigma : ℂ ≃+* ℂ) :
    RingHomInvPair sigma.symm.toRingHom sigma.toRingHom := RingHomInvPair.of_ringEquiv_symm sigma

include hprojector hs in
theorem character_fixed_of_projector
    (hocc : Feit.characterInnerProduct tau.character rho.character ≠ 0)
    (sigma : ℂ ≃+* ℂ) (S : V ≃ₛₗ[sigma.toRingHom] V)
    (hSrho : ∀ g x, S (rho g x) = rho g (S x))
    (hE : ∀ x, S (IsotypicCharacterProjectorR2.operator tau rho x) =
      IsotypicCharacterProjectorR2.operator tau rho (S x)) :
    ∀ g, sigma (tau.character g) = tau.character g := by
  letI : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨pi, hpi⟩ := HeckeCornerPrimitiveExistenceR24.exists_corner_primitive
    (K := ℂ) rho Phi e he
  obtain ⟨f, hf⟩ :=
    (Feit.characterInnerProduct_ne_zero_iff_nonzero_intertwiner tau rho).mp hocc
  obtain ⟨a, t, ht⟩ := HeckeOriginalSelectedConstituentR24.exists_equiv_selected_primitive
    rho Phi e he pi hpi tau f hf
    (HeckeIsotypicMultiplicityR25.occurrence_supported rho Phi tau e hprojector f)
  have hEPhi : ∀ x, S (Phi e x) = Phi e (S x) := by
    rw [hprojector]
    exact hE
  let T := HeckeLocalCornerSemilinearR18.response rho Phi e sigma S hEPhi
  have hmult : sigma (Feit.characterInnerProduct tau.character rho.character) =
      Feit.characterInnerProduct tau.character rho.character := by
    rw [Feit.characterInnerProduct_eq_finrank, map_natCast]
  intro g
  have h := (SemilinearCharacterTransportR22.character_transport
    (localRepresentation rho Phi e) (localRepresentation rho Phi e) sigma T
    (HeckeLocalCornerSemilinearR18.response_group_return rho Phi e sigma S hEPhi hSrho) g).symm
  rw [component_character rho Phi tau e he hprojector pi hpi t g, map_mul, hmult] at h
  exact mul_left_cancel₀ hocc h

end Feit.HeckeOriginalConstituentCoefficientFixedR28
