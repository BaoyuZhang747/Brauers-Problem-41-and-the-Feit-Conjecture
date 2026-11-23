import Feit.MultiplicityOneTwistR6
import Feit.MultiplicityOneMackeyR6
import Feit.CharacterExtensionQuotientComparison

/-! Round08 Lemma 4.14, `hc:multiplicity-one`, harish_chandra.tex 280--296.
The intersection has its literal subgroup presentations inside H and N.
The chosen H extension is induced, and its chi-isotypic trace selects ONE
actual extension on A before any coefficient automorphism is quantified.
For each automorphism fixing both base characters, the common quotient line
is constructed from the actual normal intertwiner representation. No common
return, selected extension, or new published mathematical input is assumed. -/

noncomputable section
namespace Feit.MultiplicityOneTheoremR6
open scoped Classical BigOperators
open MultiplicityOneSelectionR6 MultiplicityOneTwistR6

variable {A : Type} [Group A] [Finite A]
  (N H : Subgroup A) [N.Normal]

/-- The same actual intersection, viewed from N rather than H. -/
def intersectionCharacter (θ : Irr (N.subgroupOf H)) : H.subgroupOf N → ℂ :=
  fun m => θ ⟨⟨((m : N) : A), m.property⟩, (m : N).property⟩

include H in
theorem product_cover (hcover : N ⊔ H = ⊤) :
    ∀ a : A, ∃ n : N, ∃ h : H, a = (n : A) * (h : A) := by
  intro a
  have ha : a ∈ N ⊔ H := by rw [hcover]; trivial
  obtain ⟨n, hn, h, hh, he⟩ := Subgroup.mem_sup_of_normal_left.mp ha
  exact ⟨⟨n, hn⟩, ⟨h, hh⟩, he.symm⟩

/-- The actual coefficient-conjugate representation determines a quotient
line on H/M, transported through the canonical H/M = A/N isomorphism. -/
theorem chosen_extension_return (hcover : N ⊔ H = ⊤)
    (θ : Irr (N.subgroupOf H)) (Y : OrdinaryIrreducibleCharacter H)
    (hY : ∀ m : N.subgroupOf H, Y.character (m : H) = θ m)
    (σ : ℂ ≃+* ℂ) (hθ : ∀ m : N.subgroupOf H, σ (θ m) = θ m) :
    ∃ ℓ : A ⧸ N →* ℂˣ, ∀ h : H,
      σ (Y.character h) = (ℓ (QuotientGroup.mk' N (h : A)) : ℂ) * Y.character h := by
  let M := N.subgroupOf H
  let R := Y.representation
  let S := coordinateScalarExtension σ.toRingHom R
  letI : Representation.IsIrreducible θ.realization.representation := θ.realization.irreducible
  letI : Representation.IsIrreducible (R.comp M.subtype) :=
    MatchedTensorNormal.isIrreducible_of_character_eq θ.realization.representation
      (R.comp M.subtype) (by
        funext m
        exact (congrFun θ.realization_character m).trans (hY m).symm)
  letI : Nonempty (Fin Y.dimension) := ⟨⟨0, Y.degree_pos⟩⟩
  have hc : Representation.character (R.comp M.subtype) =
      Representation.character (S.comp M.subtype) := by
    funext m
    change Y.character (m : H) = S.character (m : H)
    rw [coordinateScalarExtension_character]
    change Y.character (m : H) = σ (Y.character (m : H))
    rw [hY, hθ]
  let d := CyclicExtensionDifference.line M R S
  let e := CharacterExtensions.commonQuotientEquiv N H hcover
  refine ⟨d.comp e.symm.toMonoidHom, ?_⟩
  intro h
  have he : e.symm (QuotientGroup.mk' N (h : A)) = QuotientGroup.mk' M h := by
    rw [← CharacterExtensions.commonQuotientEquiv_mk N H hcover h]
    exact e.symm_apply_apply _
  have hr := CyclicExtensionDifference.character_eq_line_mul M R S hc h
  rw [coordinateScalarExtension_character] at hr
  change σ (Y.character h) = (d (e.symm (QuotientGroup.mk' N (h : A))) : ℂ) * Y.character h
  rw [he]
  exact hr

/-- Lemma 4.14: every chosen H extension selects one actual A extension
whose coefficient twists agree for every automorphism fixing both bases. -/
theorem multiplicity_one_common_twists (hcover : N ⊔ H = ⊤)
    (θ : Irr (N.subgroupOf H)) (χ : Irr N)
    (hinv : ∀ a : A, ∀ n : N, χ (conjugationAction N a n) = χ n)
    (Y : OrdinaryIrreducibleCharacter H)
    (hY : ∀ m : N.subgroupOf H, Y.character (m : H) = θ m)
    (hmult : characterInnerProduct (χ : N → ℂ)
      (inducedCharacterFunction (H.subgroupOf N) (intersectionCharacter N H θ)) = 1) :
    ∃ X : OrdinaryIrreducibleCharacter A,
      (∀ n : N, X.character (n : A) = χ n) ∧
      ∀ (σ : ℂ ≃+* ℂ),
        (∀ n : N, σ (χ n) = χ n) →
        (∀ m : N.subgroupOf H, σ (θ m) = θ m) →
        ∃ ℓ : A ⧸ N →* ℂˣ,
          (∀ h : H, σ (Y.character h) =
            (ℓ (QuotientGroup.mk' N (h : A)) : ℂ) * Y.character h) ∧
          (∀ a : A, σ (X.character a) =
            (ℓ (QuotientGroup.mk' N a) : ℂ) * X.character a) := by
  letI : Fintype A := Fintype.ofFinite A
  let R := Representation.coind H.subtype Y.representation
  have hR : R.character = inducedCharacterFunction H Y.character :=
    coind_character_eq_inducedCharacterFunction H Y.representation
  have hRN : R.character ∘ N.subtype =
      inducedCharacterFunction (H.subgroupOf N) (intersectionCharacter N H θ) := by
    funext n
    change R.character (n : A) = _
    rw [hR, MultiplicityOneMackeyR6.restrict_induced H N (product_cover N H hcover) Y n]
    congr 1
    funext m
    exact hY ⟨⟨((m : N) : A), m.property⟩, (m : N).property⟩
  have hmultR : characterInnerProduct (χ : N → ℂ) (R.character ∘ N.subtype) = 1 := by
    rw [hRN]
    exact hmult
  refine ⟨selected N χ hinv R hmultR, selected_extends N χ hinv R hmultR, ?_⟩
  intro σ hχ hθ
  obtain ⟨ℓ, hℓ⟩ := chosen_extension_return N H hcover θ Y hY σ hθ
  refine ⟨ℓ, hℓ, ?_⟩
  apply selected_return N χ hinv R hmultR σ hχ ℓ
  intro a
  rw [hR]
  exact induced_return H Y.character σ (ℓ.comp (QuotientGroup.mk' N)) hℓ a

end Feit.MultiplicityOneTheoremR6
