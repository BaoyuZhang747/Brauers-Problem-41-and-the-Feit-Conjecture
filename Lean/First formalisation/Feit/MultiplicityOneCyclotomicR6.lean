import Feit.MultiplicityOneTheoremR6
import Feit.GaloisInduction

/-! The full coefficient convention of round08 Lemma 4.14:
reduction.tex 11--16 uses Qab and its actual coefficient automorphisms.
The first endpoint takes the chosen H extension with its actual cyclotomic
matrix realization. The final corollary uses precisely the already approved
BrauerRealisationInput H to obtain that data. No realization of the selected
A extension is assumed, and no automorphism is extended to all of C.
The selected A extension is constructed once before all coefficient actions. -/

noncomputable section
namespace Feit.MultiplicityOneCyclotomicR6
open scoped Classical BigOperators
open MultiplicityOneSelectionR6 MultiplicityOneTheoremR6

section Selection
variable {A V : Type} [Group A] [Finite A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (N : Subgroup A) [N.Normal] (χ : Irr N)
  (hinv : ∀ a : A, ∀ n : N, χ (conjugationAction N a n) = χ n)
  (ρ : Representation ℂ A V)
  (hmult : characterInnerProduct (χ : N → ℂ) (ρ.character ∘ N.subtype) = 1)

local instance : Fintype N := Fintype.ofFinite N

/-- Lift the unchanged projector trace to its actual cyclotomic values. -/
theorem selected_closure_formula (f : A → cyclotomicClosure)
    (hf : ∀ a, (f a : ℂ) = ρ.character a) (a : A) :
    (selected N χ hinv ρ hmult).closureCharacter a =
      χ.closureValue 1 / (Nat.card N : cyclotomicClosure) *
        ∑ n : N, χ.closureValue n⁻¹ * f (a * n) := by
  apply Subtype.ext
  have hc : ((Nat.card N : cyclotomicClosure) : ℂ) = (Nat.card N : ℂ) :=
    map_natCast cyclotomicClosure.subtype _
  simp only [IntermediateField.coe_mul, IntermediateField.coe_div,
    IntermediateField.coe_sum, hc, Irr.closureValue_coe, hf]
  exact selected_formula N χ hinv ρ hmult a

/-- Actual cyclotomic coefficient actions preserve the selected trace return. -/
theorem selected_closure_return (f : A → cyclotomicClosure)
    (hf : ∀ a, (f a : ℂ) = ρ.character a)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hχ : ∀ n : N, σ (χ.closureValue n) = χ.closureValue n)
    (δ : A ⧸ N →* cyclotomicClosureˣ)
    (hρ : ∀ a, σ (f a) = (δ (QuotientGroup.mk' N a) : cyclotomicClosure) * f a)
    (a : A) :
    σ ((selected N χ hinv ρ hmult).closureCharacter a) =
      (δ (QuotientGroup.mk' N a) : cyclotomicClosure) *
        (selected N χ hinv ρ hmult).closureCharacter a := by
  rw [selected_closure_formula N χ hinv ρ hmult f hf]
  simp only [map_mul, map_div₀, map_natCast, map_sum, hχ]
  simp_rw [hρ]
  have hn (n : N) : δ (QuotientGroup.mk' N (a * n)) = δ (QuotientGroup.mk' N a) := by
    have hq : QuotientGroup.mk' N (n : A) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr n.property
    simp only [map_mul, hq, map_one, mul_one]
  simp_rw [hn]
  calc
    _ = χ.closureValue 1 / (Nat.card N : cyclotomicClosure) *
        ((δ (QuotientGroup.mk' N a) : cyclotomicClosure) *
          ∑ n : N, χ.closureValue n⁻¹ * f (a * n)) := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      ring
    _ = _ := by ring

end Selection

section Induction
variable {A : Type*} [Group A] [Finite A] (H : Subgroup A)

/-- The actual induction finite sum has the same return over Qab. -/
theorem induced_closure_return (f : H → cyclotomicClosure)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (η : A →* cyclotomicClosureˣ)
    (hf : ∀ h : H, σ (f h) = (η h : cyclotomicClosure) * f h) (a : A) :
    σ (inducedCharacterFunctionOver H f a) =
      (η a : cyclotomicClosure) * inducedCharacterFunctionOver H f a := by
  letI : Fintype A := Fintype.ofFinite A
  have hs (x : A) : σ (inductionSummandOver H f a x) =
      (η a : cyclotomicClosure) * inductionSummandOver H f a x := by
    unfold inductionSummandOver
    split_ifs with hx
    · rw [hf]
      have he : η (x⁻¹ * a * x) = η a := by
        simp [map_mul, map_inv, mul_comm, mul_left_comm]
      rw [he]
    · simp
  unfold inducedCharacterFunctionOver
  simp only [map_mul, map_inv₀, map_natCast, map_sum, hs]
  rw [← Finset.mul_sum]
  ring

end Induction

section Manuscript
variable {A : Type} [Group A] [Finite A]
  (N H : Subgroup A) [N.Normal]

/-- The chosen actual cyclotomic realization constructs the coefficient
difference line; only the given H extension needs matrix realization. -/
theorem chosen_extension_closure_return (hcover : N ⊔ H = ⊤)
    (θ : Irr (N.subgroupOf H)) (Y : OrdinaryIrreducibleCharacter H)
    (hY : ∀ m : N.subgroupOf H, Y.character (m : H) = θ m)
    (RY : CyclotomicCharacterRealisation Y)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hθ : ∀ m : N.subgroupOf H, σ (θ.closureValue m) = θ.closureValue m) :
    ∃ δ : A ⧸ N →* cyclotomicClosureˣ, ∀ h : H,
      σ (Y.closureCharacter h) =
        (δ (QuotientGroup.mk' N (h : A)) : cyclotomicClosure) * Y.closureCharacter h := by
  let M := N.subgroupOf H
  let R := Y.representation
  let S := (RY.coefficientConjugate σ).representation
  letI : Representation.IsIrreducible θ.realization.representation := θ.realization.irreducible
  letI : Representation.IsIrreducible (R.comp M.subtype) :=
    MatchedTensorNormal.isIrreducible_of_character_eq θ.realization.representation
      (R.comp M.subtype) (by
        funext m
        exact (congrFun θ.realization_character m).trans (hY m).symm)
  letI : Nonempty (Fin Y.dimension) := ⟨⟨0, Y.degree_pos⟩⟩
  have hv (h : H) : RY.representation.character h = Y.closureCharacter h := by
    apply Subtype.ext
    exact RY.affords h
  have hm (m : M) : Y.closureCharacter (m : H) = θ.closureValue m := by
    apply Subtype.ext
    exact (hY m).trans (Irr.closureValue_coe θ m).symm
  have hc : Representation.character (R.comp M.subtype) =
      Representation.character (S.comp M.subtype) := by
    funext m
    change Y.character (m : H) = (RY.coefficientConjugate σ).character (m : H)
    rw [RY.coefficientConjugate_character, hv, hm, hθ, Irr.closureValue_coe]
    exact hY m
  let d := CyclicExtensionDifference.line M R S
  let e := CharacterExtensions.commonQuotientEquiv N H hcover
  let ℓ : A ⧸ N →* ℂˣ := d.comp e.symm.toMonoidHom
  refine ⟨LinearCharacterGalois.closure ℓ, ?_⟩
  intro h
  have he : e.symm (QuotientGroup.mk' N (h : A)) = QuotientGroup.mk' M h := by
    rw [← CharacterExtensions.commonQuotientEquiv_mk N H hcover h]
    exact e.symm_apply_apply _
  have hr := CyclicExtensionDifference.character_eq_line_mul M R S hc h
  change (RY.coefficientConjugate σ).character h =
    (d (QuotientGroup.mk' M h) : ℂ) * Y.character h at hr
  rw [RY.coefficientConjugate_character, hv] at hr
  apply Subtype.ext
  simp only [IntermediateField.coe_mul, LinearCharacterGalois.closure_coe]
  change (σ (Y.closureCharacter h) : ℂ) =
    (d (e.symm (QuotientGroup.mk' N (h : A))) : ℂ) * Y.character h
  rw [he]
  exact hr

/-- Lemma 4.14 in the manuscript coefficient convention, with the chosen
H extension supplied in its actual Qab matrix model. -/
theorem multiplicity_one_common_twists_realized (hcover : N ⊔ H = ⊤)
    (θ : Irr (N.subgroupOf H)) (χ : Irr N)
    (hinv : ∀ a : A, ∀ n : N, χ (conjugationAction N a n) = χ n)
    (Y : OrdinaryIrreducibleCharacter H)
    (hY : ∀ m : N.subgroupOf H, Y.character (m : H) = θ m)
    (RY : CyclotomicCharacterRealisation Y)
    (hmult : characterInnerProduct (χ : N → ℂ)
      (inducedCharacterFunction (H.subgroupOf N) (intersectionCharacter N H θ)) = 1) :
    ∃ X : OrdinaryIrreducibleCharacter A,
      (∀ n : N, X.character (n : A) = χ n) ∧
      ∀ (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure),
        (∀ n : N, σ (χ.closureValue n) = χ.closureValue n) →
        (∀ m : N.subgroupOf H, σ (θ.closureValue m) = θ.closureValue m) →
        ∃ δ : A ⧸ N →* cyclotomicClosureˣ,
          (∀ h : H, σ (Y.closureCharacter h) =
            (δ (QuotientGroup.mk' N (h : A)) : cyclotomicClosure) * Y.closureCharacter h) ∧
          (∀ a : A, σ (X.closureCharacter a) =
            (δ (QuotientGroup.mk' N a) : cyclotomicClosure) * X.closureCharacter a) := by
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
  let f := inducedCharacterFunctionOver H Y.closureCharacter
  have hf (a : A) : (f a : ℂ) = R.character a := by
    rw [hR]
    exact cyclotomic_inducedCharacterFunction_coe H Y.closureCharacter a
  refine ⟨selected N χ hinv R hmultR, selected_extends N χ hinv R hmultR, ?_⟩
  intro σ hχ hθ
  obtain ⟨δ, hδ⟩ := chosen_extension_closure_return N H hcover θ Y hY RY σ hθ
  refine ⟨δ, hδ, ?_⟩
  apply selected_closure_return N χ hinv R hmultR f hf σ hχ δ
  intro a
  exact induced_closure_return H Y.closureCharacter σ
    (δ.comp (QuotientGroup.mk' N)) hδ a

/-- Arbitrary chosen ordinary H extensions satisfy the full Qab statement,
conditional only on the inherited, approved Brauer realization input for H. -/
theorem multiplicity_one_common_twists (hH : BrauerRealisationInput H)
    (hcover : N ⊔ H = ⊤) (θ : Irr (N.subgroupOf H)) (χ : Irr N)
    (hinv : ∀ a : A, ∀ n : N, χ (conjugationAction N a n) = χ n)
    (Y : OrdinaryIrreducibleCharacter H)
    (hY : ∀ m : N.subgroupOf H, Y.character (m : H) = θ m)
    (hmult : characterInnerProduct (χ : N → ℂ)
      (inducedCharacterFunction (H.subgroupOf N) (intersectionCharacter N H θ)) = 1) :
    ∃ X : OrdinaryIrreducibleCharacter A,
      (∀ n : N, X.character (n : A) = χ n) ∧
      ∀ (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure),
        (∀ n : N, σ (χ.closureValue n) = χ.closureValue n) →
        (∀ m : N.subgroupOf H, σ (θ.closureValue m) = θ.closureValue m) →
        ∃ δ : A ⧸ N →* cyclotomicClosureˣ,
          (∀ h : H, σ (Y.closureCharacter h) =
            (δ (QuotientGroup.mk' N (h : A)) : cyclotomicClosure) * Y.closureCharacter h) ∧
          (∀ a : A, σ (X.closureCharacter a) =
            (δ (QuotientGroup.mk' N a) : cyclotomicClosure) * X.closureCharacter a) :=
  multiplicity_one_common_twists_realized N H hcover θ χ hinv Y hY (hH.realise Y) hmult

end Manuscript
end Feit.MultiplicityOneCyclotomicR6
