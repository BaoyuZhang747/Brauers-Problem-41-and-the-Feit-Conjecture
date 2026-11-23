import Feit.TypeASourceTransportR43
import Feit.CharacterTypes
import Feit.ChiefFactorSource

/-!
# From actual irreducible trace characters to the prescribed source character

Family constructions often use `chi : Irr T` and its chosen realization.
The source condition instead prescribes an arbitrary ordinary realization
`rho`. Their trace functions agree, but the realizations need not be equal.
This file transports the existing matched pair along the identity group
isomorphism using that exact trace equality. The same upper/lower matrices
and full automorphism stabilizer are retained. The already proved R43
restriction supplies the full inverse image of each prescribed outer group.

No family construction is postulated. Each caller must construct its full
matched witness for every actual `Irr T`, on the stated cover. Exceptional
families that only provide prescribed-subgroup witnesses keep the existing
`TypeAPrescribedSourceEquivR43` route; they are not strengthened here.
-/

noncomputable section
set_option Elab.async false
namespace Feit.IrrSourceConditionAssemblyR54

universe u
variable {T : Type u} [Group T]

/-- Recover the prescribed ordinary realization from the exact same trace
character, without identifying its matrices with the chosen realization. -/
def ordinaryFullOfIrr (rho : OrdinaryIrreducibleCharacter T)
    (P : CyclotomicMatchedPairRealization T (Irr.ofOrdinary rho).realization
      (Irr.ofOrdinary rho).realization.automorphismStabilizer) :
    CyclotomicMatchedPairRealization T rho rho.automorphismStabilizer :=
  TypeASourceTransportR43.onEquiv P rho (MulEquiv.refl T)
    (fun t => congrFun (Irr.realization_character (Irr.ofOrdinary rho)) t)
    rho.automorphismStabilizer
    (TypeASourceTransportR43.stabilizer_map_of_trace rho (MulEquiv.refl T)
      (fun t => congrFun (Irr.realization_character (Irr.ofOrdinary rho)) t))

@[simp] theorem ordinaryFullOfIrr_upper (rho : OrdinaryIrreducibleCharacter T)
    (P : CyclotomicMatchedPairRealization T (Irr.ofOrdinary rho).realization
      (Irr.ofOrdinary rho).realization.automorphismStabilizer) :
    (ordinaryFullOfIrr rho P).pair.upper = P.pair.upper := rfl

@[simp] theorem ordinaryFullOfIrr_lower (rho : OrdinaryIrreducibleCharacter T)
    (P : CyclotomicMatchedPairRealization T (Irr.ofOrdinary rho).realization
      (Irr.ofOrdinary rho).realization.automorphismStabilizer) :
    (ordinaryFullOfIrr rho P).pair.lower = P.pair.lower := rfl

/-- Apply only the retained full-preimage restriction after converting the
actual trace-character producer to every prescribed ordinary realization. -/
theorem sourceCondition_of_irr_fullStabilizer
    (hfull : forall chi : Irr T,
      Nonempty (CyclotomicMatchedPairRealization T chi.realization
        chi.realization.automorphismStabilizer)) : CyclotomicSourceCondition T := by
  apply TypeASourceTransportR43.sourceCondition_of_fullStabilizer
  intro rho
  obtain ⟨P⟩ := hfull (Irr.ofOrdinary rho)
  exact ⟨ordinaryFullOfIrr rho P⟩

/-- Attach this actual finite universal cover, rather than a family name or
an unrelated isomorphic cover, to the constructed source condition. -/
theorem has_source_of_irr_fullStabilizer (S : NonabelianFiniteSimpleGroup.{u})
    (C : FiniteUniversalCover S)
    (hfull : forall chi : Irr C.Carrier,
      Nonempty (CyclotomicMatchedPairRealization C.Carrier chi.realization
        chi.realization.automorphismStabilizer)) : HasCyclotomicSource S :=
  ⟨C, sourceCondition_of_irr_fullStabilizer hfull⟩

end Feit.IrrSourceConditionAssemblyR54
