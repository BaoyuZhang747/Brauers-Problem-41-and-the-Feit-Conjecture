import Feit.CoprimeMultiplicitySourceGeometryR2
import Feit.CoprimeMultiplicityCentralizerR2

/-! The source lower character constructs its normalized extension on the
literal H, retaining the prescribed upper R throughout. -/
noncomputable section
namespace Feit.CoprimeMultiplicitySourceGeometryR2
open VirtualMultiplicity CoprimeMultiplicityNormalizationR2

variable {E : Type*} [Group E] [Finite E] (T H : Subgroup E) [T.Normal]
  (R : OrdinaryIrreducibleCharacter E) (ρ : OrdinaryIrreducibleCharacter T)
  (ψ : OrdinaryIrreducibleCharacter (T ⊓ H : Subgroup E))

/-- An extension of the literal source ψ, with actual Hom determinant one and
common scalar on every element of the full source centralizer. -/
theorem exists_source_normalized_extension
    (hR : ∀ t : T, R.character t.val = ρ.character t)
    (p m : ℕ) (hp : p.Prime) (hm : m.Coprime p)
    (hQ : IsPGroup p (H ⧸ T.subgroupOf H))
    (hC : Subgroup.centralizer (T : Set E) ≤ H)
    (hinv : ∀ h : H, ∀ x : (T ⊓ H : Subgroup E),
      ψ.character (intersectionAction T H h x) = ψ.character x)
    (hmult : characterInnerProduct ψ.character
      (fun x : (T ⊓ H : Subgroup E) => ρ.character ⟨x.val,x.property.1⟩) = (m : ℂ)) :
    ∃ Y : OrdinaryIrreducibleCharacter H,
      (∀ x : (T ⊓ H : Subgroup E), Y.character ⟨x.val,x.property.2⟩ = ψ.character x) ∧
      Module.finrank ℂ (Space (T.subgroupOf H) Y.representation (R.representation.comp H.subtype)) = m ∧
      determinantLine (representation (T.subgroupOf H) Y.representation (R.representation.comp H.subtype)) = 1 ∧
      ∀ c : Subgroup.centralizer (T : Set E),
        Y.representation ⟨c.val,hC c.property⟩ =
          (R.character c.val / (R.degree : ℂ)) • (1 : Module.End ℂ (Fin Y.dimension → ℂ)) := by
  let : Representation.IsIrreducible (R.representation.comp T.subtype) :=
    prescribed_normal_irreducible T R ρ hR
  obtain ⟨Z,hZ,hi,hd,hdet,hs⟩ :=
    CoprimeMultiplicityCentralizerR2.exists_normalized_extension_with_full_centralizer
      T H R.representation (lowerCharacter T H ψ) p m hp hm hQ hC
      (lowerCharacter_invariant T H ψ hinv)
      ((prescribed_pairing T H R ρ ψ hR).trans hmult)
  let Y : OrdinaryIrreducibleCharacter H := ⟨(lowerCharacter T H ψ).dimension,Z,hi⟩
  refine ⟨Y,?_,hd,hdet,?_⟩
  · intro x
    change Representation.character (Z.comp (T.subgroupOf H).subtype) ((intersectionEquiv T H).symm x) = ψ.character x
    rw [hZ]
    rfl
  · intro c
    change Z ⟨c.val,hC c.property⟩ = _
    rw [hs]
    congr 1
    have he := CentralizerScalar.normalized_trace T R.representation c
    simpa only [OrdinaryIrreducibleCharacter.character, OrdinaryIrreducibleCharacter.degree,
      Module.finrank_pi, Fintype.card_fin] using he.symm

end Feit.CoprimeMultiplicitySourceGeometryR2
