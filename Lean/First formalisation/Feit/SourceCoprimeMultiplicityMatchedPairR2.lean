import Feit.CoprimeMultiplicitySourceNormalizationR2
import Feit.CoprimeMultiplicityGaloisR2
import Feit.OrdinaryFixedRealizationR2

/-! The literal source `fin:coprime-multiplicity`: construct one lower
extension and one matched pair for the prescribed upper character R.
Only the published Brauer realization input remains explicit. -/
noncomputable section
namespace Feit.CoprimeMultiplicitySourceGeometryR2
open VirtualMultiplicity CoprimeMultiplicityNormalizationR2

variable {E : Type*} [Group E] [Finite E] (T H : Subgroup E) [T.Normal]
  (R : OrdinaryIrreducibleCharacter E) (ρ : OrdinaryIrreducibleCharacter T)
  (ψ : OrdinaryIrreducibleCharacter (T ⊓ H : Subgroup E))

/-- The source lemma with its original intersection, action image and prescribed R.
The single lower extension and both coefficient realizations are selected before
quantifying over all automorphisms fixing the original lower character field. -/
theorem exists_source_matched_pair
    (hTH : T ⊔ H = ⊤) (hC : Subgroup.centralizer (T : Set E) ≤ H) (hM : T ⊓ H < T)
    (p m : ℕ) (hp : p.Prime) (hm : m.Coprime p)
    (hQ : IsPGroup p (H ⧸ T.subgroupOf H))
    (hR : ∀ t : T, R.character t.val = ρ.character t)
    (hinv : ∀ h : H, ∀ x : (T ⊓ H : Subgroup E),
      ψ.character (intersectionAction T H h x) = ψ.character x)
    (hmult : characterInnerProduct ψ.character
      (fun x : (T ⊓ H : Subgroup E) => ρ.character ⟨x.val,x.property.1⟩) = (m : ℂ))
    (hfields : ρ.field ≤ ψ.field)
    (hE : BrauerRealisationInput E) (hH : BrauerRealisationInput H) :
    ∃ Y : OrdinaryIrreducibleCharacter H,
      (∀ x : (T ⊓ H : Subgroup E), Y.character ⟨x.val,x.property.2⟩ = ψ.character x) ∧
      ∃ P : CyclotomicMatchedPairData T H ρ (conjugationImage T),
        P.alpha = ψ ∧
        (∀ g : E, (P.upper.character g : ℂ) = R.character g) ∧
        (∀ h : H, (P.lower.character h : ℂ) = Y.character h) := by
  let : Representation.IsIrreducible (R.representation.comp T.subtype) :=
    prescribed_normal_irreducible T R ρ hR
  obtain ⟨Y,hY,hd,hdet,hs⟩ := exists_source_normalized_extension T H R ρ ψ
    hR p m hp hm hQ hC hinv hmult
  let R₀ := (hE.realise R).representation
  let Y₀ := (hH.realise Y).representation
  let μ := CentralizerScalar.character T R.representation
  let μ₀ := LinearCharacterGalois.closure μ
  have hμ (c : Subgroup.centralizer (T : Set E)) :
      R.character c.val / (R.degree : ℂ) = (μ c : ℂ) := by
    simpa only [OrdinaryIrreducibleCharacter.character, OrdinaryIrreducibleCharacter.degree,
      Module.finrank_pi, Fintype.card_fin] using
      CentralizerScalar.normalized_trace T R.representation c
  have hR₀ (t : T) : (R₀.character t.val : ℂ) = ρ.character t :=
    ((hE.realise R).affords t.val).trans (hR t)
  have hY₀ (x : (T ⊓ H : Subgroup E)) :
      (Y₀.character ⟨x.val,x.property.2⟩ : ℂ) = ψ.character x :=
    ((hH.realise Y).affords ⟨x.val,x.property.2⟩).trans (hY x)
  have hRs (c : Subgroup.centralizer (T : Set E)) :
      R₀ c.val = (μ₀ c : cyclotomicClosure) • (1 : Module.End cyclotomicClosure (Fin R.degree → cyclotomicClosure)) := by
    apply OrdinaryFixedRealizationR2.scalar R hE c.val (μ₀ c)
    simpa only [μ₀, LinearCharacterGalois.closure_coe] using
      CentralizerScalar.representation_eq_scalar T R.representation c
  have hYs (c : Subgroup.centralizer (T : Set E)) :
      Y₀ ⟨c.val,hC c.property⟩ = (μ₀ c : cyclotomicClosure) •
        (1 : Module.End cyclotomicClosure (Fin Y.degree → cyclotomicClosure)) := by
    apply OrdinaryFixedRealizationR2.scalar Y hH ⟨c.val,hC c.property⟩ (μ₀ c)
    rw [hs c, hμ c]
    simp only [μ₀, LinearCharacterGalois.closure_coe]
  have hy : ∀ x : T.subgroupOf H, Y.character x.val = (lowerCharacter T H ψ).character x :=
    fun x => hY (intersectionEquiv T H x)
  obtain ⟨a,ha⟩ := hQ.exists_card_dvd_pow
  have hcop : (Module.finrank ℂ (Space (T.subgroupOf H) Y.representation
      (R.representation.comp H.subtype))).Coprime (Nat.card (H ⧸ T.subgroupOf H)) := by
    rw [hd]
    exact (hm.pow_right a).of_dvd_right ha
  have returns : ∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure ψ.field σ → Nonempty (CyclotomicCommonReturn T H R₀ Y₀ σ) := by
    intro σ hσ
    obtain ⟨a,haR,haY⟩ := CoprimeMultiplicityGaloisR2.common_ordinary_return
      T H ρ (lowerCharacter T H ψ) R Y hR hy
      (by simpa only [lowerCharacter_field] using hfields) hE hH hcop hdet σ
      (by simpa only [lowerCharacter_field] using hσ)
    obtain ⟨u,hu⟩ := OrdinaryFixedRealizationR2.matrix_return R hE σ
      (a.comp (QuotientGroup.mk' T)) haR
    obtain ⟨v,hv⟩ := OrdinaryFixedRealizationR2.matrix_return Y hH σ
      (a.comp ((QuotientGroup.mk' T).comp H.subtype)) haY
    refine ⟨{ returnCharacter := LinearCharacterGalois.closure a
              upperConjugator := u
              lowerConjugator := v
              upper_return := ?_
              lower_return := ?_ }⟩
    · intro g
      have hc : (LinearCharacterGalois.closure (a.comp (QuotientGroup.mk' T)) g : cyclotomicClosure) =
          (LinearCharacterGalois.closure a (QuotientGroup.mk' T g) : cyclotomicClosure) := by
        apply Subtype.ext
        simp only [LinearCharacterGalois.closure_coe, MonoidHom.comp_apply]
      simpa only [hc] using hu g
    · intro h
      have hc : (LinearCharacterGalois.closure
          (a.comp ((QuotientGroup.mk' T).comp H.subtype)) h : cyclotomicClosure) =
          (LinearCharacterGalois.closure a (QuotientGroup.mk' T h.val) : cyclotomicClosure) := by
        apply Subtype.ext
        simp only [LinearCharacterGalois.closure_coe, MonoidHom.comp_apply, Subgroup.subtype_apply]
      simpa only [hc] using hv h
  let P := cyclotomicMatchedPairOfRepresentations T H ρ ψ (geometry T H hTH hC hM)
    R₀ Y₀ hR₀ hY₀ μ₀
    (fun c v => by rw [hRs c]; rfl)
    (fun c v => by rw [hYs c]; rfl) returns
  exact ⟨Y,hY,P,rfl,(hE.realise R).affords,(hH.realise Y).affords⟩

end Feit.CoprimeMultiplicitySourceGeometryR2
