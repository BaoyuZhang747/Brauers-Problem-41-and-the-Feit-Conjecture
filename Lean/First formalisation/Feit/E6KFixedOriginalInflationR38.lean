import Feit.CentralInflationTransportR34

/-! The K-valued case in the E6 cyclotomic-subgroup lemma, part (ii).
The original normal group, prescribed inflated character, and actual lifted
automorphism subgroup are retained by the central-inflation construction.
The common quotient line is proved trivial from the two value-field bounds. -/

noncomputable section
namespace Feit.E6KFixedOriginalInflationR38

open CentralInflationGeometryR11 CentralInflationSupplementR11

universe u

variable {G N : Type u} [Group G] [Finite G] [Group N] [Finite N]

theorem exists_original_realization
    (B : Subgroup (MulAut N)) (hB : ∀ n : N, MulAut.conj n ∈ B)
    (e : G ≃* B) (S H : Subgroup G) [S.Normal]
    (hS : S.map e.toMonoidHom = innerSubgroup B hB)
    (X : Irr G) (Y : Irr H)
    (hX : Representation.IsIrreducible
      (X.realization.representation.comp S.subtype))
    (hY : Representation.IsIrreducible (Y.realization.representation.comp
      (Subgroup.inclusion (inf_le_right : S ⊓ H ≤ H))))
    (K : IntermediateField ℚ ℂ)
    (hXfield : X.field ≤ K) (hYfield : Y.field ≤ K)
    (hLower : (CentralInflationTransportR34.originalLower S H Y hY).field = K)
    (hDegree : Y.degree = 1)
    (hG : BrauerRealisationInput G) (hH : BrauerRealisationInput H)
    (hBB : BrauerRealisationInput B)
    (hBH : BrauerRealisationInput
      (CentralInflationTransportR34.transportedLower B e H))
    (hSup : S ⊔ H = ⊤) (hProper : S ⊓ H < S)
    (chi : OrdinaryIrreducibleCharacter N)
    (hchi : ∀ n : N, X (e.symm (innerMap B hB n)) = chi.character n) :
    ∃ P : CyclotomicMatchedPairRealization N chi B,
      P.pair.alpha.field = K ∧ P.pair.alpha.degree = 1 := by
  have hReturn : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure
        (CentralInflationTransportR34.originalLower S H Y hY).field sigma →
        ∃ a : G ⧸ S →* ℂˣ,
          Irr.galoisConjugate hG sigma X =
            X.twist (a.comp (QuotientGroup.mk' S)) ∧
          Irr.galoisConjugate hH sigma Y =
            Y.twist (a.comp ((QuotientGroup.mk' S).comp H.subtype)) := by
    intro sigma hfix
    have hfixK : FixesFieldInCyclotomicClosure K sigma := by
      simpa only [hLower] using hfix
    have hx : Irr.galoisConjugate hG sigma X = X :=
      (Irr.galoisConjugate_eq_self_iff hG sigma X).mpr
        (fun z hz => hfixK z (hXfield hz))
    have hy : Irr.galoisConjugate hH sigma Y = Y :=
      (Irr.galoisConjugate_eq_self_iff hH sigma Y).mpr
        (fun z hz => hfixK z (hYfield hz))
    refine ⟨1, ?_, ?_⟩
    · simpa only [MonoidHom.one_comp, Irr.twist_one] using hx
    · simpa only [MonoidHom.one_comp, Irr.twist_one] using hy
  obtain ⟨P, hField, hDeg⟩ :=
    CentralInflationTransportR34.exists_original_realization
      B hB e S H hS X Y hX hY hG hH hBB hBH hSup hProper hReturn chi hchi
  exact ⟨P, hField.trans hLower, hDeg.trans hDegree⟩

end Feit.E6KFixedOriginalInflationR38
