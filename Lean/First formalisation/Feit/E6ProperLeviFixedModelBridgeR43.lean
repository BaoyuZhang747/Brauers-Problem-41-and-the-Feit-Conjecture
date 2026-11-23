import Feit.QuotientCharacterCommonReturnR11
import Feit.ExceptionalProperLeviCyclicRelationR33

/-! E6 proper-Levi B2--B5: turn the two characters on the SAME generated
cover into fixed cyclotomic models, retaining a possibly nontrivial full
centralizer. The normalized trace equality and common CHARACTER returns
are internal outputs of SkewLeviGeneratedCoverEndpointR9, not new cited
inputs. Schur's lemma supplies the scalar homomorphism; the two fixed
Brauer models and their common MATRIX returns are constructed here.
No cyclic quotient, split extension, trivial centralizer, or realization
over the character field is assumed. The two odd twisted E6 anti-line
exceptions are not admitted by this bridge: its geometric caller still
has to supply the generated-cover character outputs. -/

noncomputable section
set_option Elab.async false
namespace Feit.E6ProperLeviFixedModelBridgeR43
open CoprimeMultiplicitySourceGeometryR2

variable {A : Type} [Group A] [Finite A]
  (N H : Subgroup A) [N.Normal]
  (rho : OrdinaryIrreducibleCharacter N)
  (theta : OrdinaryIrreducibleCharacter (N ⊓ H : Subgroup A))
  (X : Irr A) (Y : Irr H)

/-- The actual full centralizer maps into the lower full centralizer.
This uses only centralizing N, not centrality in the ambient actor. -/
def lowerCentralizer (hC : Subgroup.centralizer (N : Set A) ≤ H)
    (c : Subgroup.centralizer (N : Set A)) :
    Subgroup.centralizer (N.subgroupOf H : Set H) :=
  ⟨⟨c.val, hC c.property⟩, by
    intro m hm
    apply Subtype.ext
    exact c.property m.val hm⟩

/-- Both models are fixed before sigma. Normalized centralizer equality
is converted into the same actual scalar character, rather than assuming
that scalar data or the desired matched-pair relation. -/
theorem exists_matched_pair
    (hNH : N ⊔ H = ⊤)
    (hC : Subgroup.centralizer (N : Set A) ≤ H)
    (hproper : N ⊓ H < N)
    (hX : ∀ n : N, X n.val = rho.character n)
    (hY : ∀ m : (N ⊓ H : Subgroup A),
      Y ⟨m.val, m.property.2⟩ = theta.character m)
    (hnormalized : ∀ c : Subgroup.centralizer (N : Set A),
      X c.val / X 1 = Y ⟨c.val, hC c.property⟩ / Y 1)
    (hA : BrauerRealisationInput A) (hH : BrauerRealisationInput H)
    (hreturns : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure theta.field sigma →
      ∃ a : A ⧸ N →* ℂˣ,
        Irr.galoisConjugate hA sigma X = X.twist (a.comp (QuotientGroup.mk' N)) ∧
        Irr.galoisConjugate hH sigma Y =
          Y.twist (a.comp ((QuotientGroup.mk' N).comp H.subtype))) :
    ∃ P : CyclotomicMatchedPairData N H rho (conjugationImage N),
      P.alpha = theta ∧
      (∀ g : A, (P.upper.character g : ℂ) = X g) ∧
      (∀ h : H, (P.lower.character h : ℂ) = Y h) := by
  let : Representation.IsIrreducible (X.realization.representation.comp N.subtype) :=
    prescribed_normal_irreducible N X.realization rho
      (fun n => (congrFun X.realization_character n.val).trans (hX n))
  let low := lowerCharacter N H theta
  let : Representation.IsIrreducible
      (Y.realization.representation.comp (N.subgroupOf H).subtype) :=
    prescribed_normal_irreducible (N.subgroupOf H) Y.realization low
      (fun m => (congrFun Y.realization_character m.val).trans
        (hY (intersectionEquiv N H m)))
  let mu := CentralizerScalar.character N X.realization.representation
  let mu0 := LinearCharacterGalois.closure mu
  let nu := CentralizerScalar.character (N.subgroupOf H) Y.realization.representation
  have hmu (c : Subgroup.centralizer (N : Set A)) :
      X c.val / X 1 = (mu c : ℂ) := by
    have hs := CentralizerScalar.normalized_trace N X.realization.representation c
    change X.realization.character c.val /
      (Module.finrank ℂ (Fin X.realization.degree → ℂ) : ℂ) = _ at hs
    simpa only [Module.finrank_pi, Fintype.card_fin, Irr.realization_character,
      Irr.apply_one, Irr.degree] using hs
  have hnu (c : Subgroup.centralizer (N : Set A)) :
      Y ⟨c.val, hC c.property⟩ / Y 1 = (nu (lowerCentralizer N H hC c) : ℂ) := by
    have hs := CentralizerScalar.normalized_trace (N.subgroupOf H)
      Y.realization.representation (lowerCentralizer N H hC c)
    change Y.realization.character ⟨c.val, hC c.property⟩ /
      (Module.finrank ℂ (Fin Y.realization.degree → ℂ) : ℂ) = _ at hs
    simpa only [Module.finrank_pi, Fintype.card_fin, Irr.realization_character,
      Irr.apply_one, Irr.degree] using hs
  have hsame (c : Subgroup.centralizer (N : Set A)) :
      (nu (lowerCentralizer N H hC c) : ℂ) = (mu c : ℂ) :=
    (hnu c).symm.trans ((hnormalized c).symm.trans (hmu c))
  let R := (hA.realise X.realization).representation
  let S := (hH.realise Y.realization).representation
  have hR (n : N) : (R.character n.val : ℂ) = rho.character n :=
    ((hA.realise X.realization).affords n.val).trans
      ((congrFun X.realization_character n.val).trans (hX n))
  have hS (m : (N ⊓ H : Subgroup A)) :
      (S.character ⟨m.val, m.property.2⟩ : ℂ) = theta.character m :=
    ((hH.realise Y.realization).affords _).trans
      ((congrFun Y.realization_character _).trans (hY m))
  have hRs (c : Subgroup.centralizer (N : Set A)) :
      R c.val = (mu0 c : cyclotomicClosure) •
        (1 : Module.End cyclotomicClosure (Fin X.realization.degree → cyclotomicClosure)) := by
    apply OrdinaryFixedRealizationR2.scalar X.realization hA c.val (mu0 c)
    simpa only [mu0, LinearCharacterGalois.closure_coe] using
      CentralizerScalar.representation_eq_scalar N X.realization.representation c
  have hSs (c : Subgroup.centralizer (N : Set A)) :
      S ⟨c.val, hC c.property⟩ = (mu0 c : cyclotomicClosure) •
        (1 : Module.End cyclotomicClosure (Fin Y.realization.degree → cyclotomicClosure)) := by
    apply OrdinaryFixedRealizationR2.scalar Y.realization hH ⟨c.val, hC c.property⟩ (mu0 c)
    have hs := CentralizerScalar.representation_eq_scalar (N.subgroupOf H)
      Y.realization.representation (lowerCentralizer N H hC c)
    change Y.realization.representation ⟨c.val, hC c.property⟩ =
      (nu (lowerCentralizer N H hC c) : ℂ) • _ at hs
    rw [hsame c] at hs
    simpa only [mu0, LinearCharacterGalois.closure_coe] using hs
  let geo := geometry N H hNH hC hproper
  let P := cyclotomicMatchedPairOfRepresentations N H rho theta geo R S hR hS mu0
    (fun c v => by rw [hRs c]; rfl)
    (fun c v => by rw [hSs c]; rfl)
    (by
      intro sigma hfix
      obtain ⟨a, haX, haY⟩ := hreturns sigma hfix
      obtain ⟨Q, _⟩ := QuotientCharacterCommonReturnR11.exists_common_return
        N H X Y hA hH sigma a haX haY
      exact ⟨Q⟩)
  refine ⟨P, rfl, ?_, ?_⟩
  · intro g
    exact ((hA.realise X.realization).affords g).trans (congrFun X.realization_character g)
  · intro h
    exact ((hH.realise Y.realization).affords h).trans (congrFun Y.realization_character h)

end Feit.E6ProperLeviFixedModelBridgeR43
