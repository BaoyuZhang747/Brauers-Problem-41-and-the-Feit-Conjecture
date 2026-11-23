import Feit.CoprimeMultiplicityReturnR2
import Feit.CyclicExtensionTorsor
import Feit.ExtensionGaloisActions

/-!+# Common Galois returns for the same normalized extensions

The actual extension torsor constructs the two individual return lines from
fixedness of the normal character fields. The coefficient Hom determinant
comparison then identifies their restrictions. The prescribed upper and
lower ordinary representations stay fixed before quantifying over every
automorphism of the cyclotomic closure fixing the lower character field.
Only the published Brauer realization inputs remain explicit.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.CoprimeMultiplicityGaloisR2
open VirtualMultiplicity CoprimeMultiplicityNormalizationR2 CoprimeMultiplicityReturnR2

section SingleReturn
variable {G : Type*} [Group G] [Finite G]

/-- An ordinary return on actual character functions produces an equivalence
between the two corresponding coefficient embeddings of the original
published realization, with no complex automorphism extension. -/
theorem coefficient_return_equiv (X : OrdinaryIrreducibleCharacter G)
    (hG : BrauerRealisationInput G) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (a : G →* ℂˣ)
    (ha : Irr.galoisConjugate hG σ (Irr.ofOrdinary X) = (Irr.ofOrdinary X).twist a) :
    Nonempty (Representation.Equiv
      (coordinateScalarExtension (cyclotomicClosure.subtype.comp σ.toRingHom)
        (hG.realise X).representation)
      (WreathTensor.scalarTwist a
        (coordinateScalarExtension cyclotomicClosure.subtype (hG.realise X).representation))) := by
  let : Representation.IsIrreducible
      (coordinateScalarExtension (cyclotomicClosure.subtype.comp σ.toRingHom)
        (hG.realise X).representation) := (X.coefficientConjugate hG σ).irreducible
  apply nonempty_representationEquiv_of_character_eq_of_irreducible_left
  funext g
  have he := congrArg (fun χ : Irr G => χ g) ha
  rw [Irr.galoisConjugate_apply, Irr.twist_apply] at he
  have hv : (Irr.ofOrdinary X).closureValue g = (hG.realise X).representation.character g := by
    apply Subtype.ext
    rw [Irr.closureValue_coe, Irr.coe_ofOrdinary]
    exact ((hG.realise X).affords g).symm
  rw [hv] at he
  rw [coordinateScalarExtension_character]
  change (σ ((hG.realise X).representation.character g) : ℂ) =
    LinearMap.trace ℂ _ ((a g : ℂ) •
      coordinateScalarExtension cyclotomicClosure.subtype (hG.realise X).representation g)
  rw [map_smul]
  change _ = (a g : ℂ) *
    (coordinateScalarExtension cyclotomicClosure.subtype (hG.realise X).representation).character g
  rw [coordinateScalarExtension_character]
  change _ = (a g : ℂ) * ((hG.realise X).representation.character g : ℂ)
  rw [(hG.realise X).affords]
  exact he

/-- Individual extension returns are obtained from the proved actual torsor;
no cyclicity assumption on the finite quotient is needed. -/
theorem exists_ordinary_return (N : Subgroup G) [N.Normal]
    (ρ : OrdinaryIrreducibleCharacter N) (X : OrdinaryIrreducibleCharacter G)
    (hX : ∀ n : N, X.character (n : G) = ρ.character n)
    (hG : BrauerRealisationInput G) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure ρ.field σ) :
    ∃ a : G ⧸ N →* ℂˣ,
      Irr.galoisConjugate hG σ (Irr.ofOrdinary X) =
        (Irr.ofOrdinary X).twist (a.comp (QuotientGroup.mk' N)) := by
  let x : CharacterExtensions N (Irr.ofOrdinary ρ) := ⟨Irr.ofOrdinary X, hX⟩
  obtain ⟨a, ha, _⟩ := CharacterExtensions.existsUnique_twist N (Irr.ofOrdinary ρ) x
    (CharacterExtensions.galois N (Irr.ofOrdinary ρ) hG σ hσ x)
  exact ⟨a, (congrArg Subtype.val ha).symm⟩

end SingleReturn

section CommonReturn
variable {A : Type*} [Group A] [Finite A]
  (N H : Subgroup A) [N.Normal]
  (ρ : OrdinaryIrreducibleCharacter N)
  (ψ : OrdinaryIrreducibleCharacter (N.subgroupOf H))
  (R : OrdinaryIrreducibleCharacter A) (Y : OrdinaryIrreducibleCharacter H)

/-- All coefficient automorphisms fixing the lower character field have
one common quotient return on the two already normalized extensions. The
upper representation and the lower extension are exactly the supplied pair. -/
theorem common_ordinary_return
    (hR : ∀ n : N, R.character (n : A) = ρ.character n)
    (hY : ∀ n : N.subgroupOf H, Y.character (n : H) = ψ.character n)
    (hfields : ρ.field ≤ ψ.field)
    (hA : BrauerRealisationInput A) (hH : BrauerRealisationInput H)
    (hm : (Module.finrank ℂ (Space (N.subgroupOf H) Y.representation
      (R.representation.comp H.subtype))).Coprime (Nat.card (H ⧸ N.subgroupOf H)))
    (hdet : determinantLine (representation (N.subgroupOf H) Y.representation
      (R.representation.comp H.subtype)) = 1)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure ψ.field σ) :
    ∃ a : A ⧸ N →* ℂˣ,
      Irr.galoisConjugate hA σ (Irr.ofOrdinary R) =
        (Irr.ofOrdinary R).twist (a.comp (QuotientGroup.mk' N)) ∧
      Irr.galoisConjugate hH σ (Irr.ofOrdinary Y) =
        (Irr.ofOrdinary Y).twist (a.comp ((QuotientGroup.mk' N).comp H.subtype)) := by
  let M := N.subgroupOf H
  let : Fintype M := Fintype.ofFinite M
  obtain ⟨a, ha⟩ := exists_ordinary_return N ρ R hR hA σ (fun x hx => hσ x (hfields hx))
  obtain ⟨b, hb⟩ := exists_ordinary_return M ψ Y hY hH σ hσ
  let qmap : H ⧸ M →* A ⧸ N := QuotientGroup.map M N H.subtype le_rfl
  let R₀ := (hA.realise R).representation
  let Y₀ := (hH.realise Y).representation
  let eR : Representation.Equiv (R.representation.comp H.subtype)
      (coordinateScalarExtension cyclotomicClosure.subtype (R₀.comp H.subtype)) :=
    .mk (hA.realise R).equivalence.toLinearEquiv
      (fun h => (hA.realise R).equivalence.toIntertwiningMap.isIntertwining' (h : A))
  let eY := (hH.realise Y).equivalence
  have hdim := (homCongr M eY eR).finrank_eq
  have hmc : (Module.finrank ℂ
      (Space M (coordinateScalarExtension cyclotomicClosure.subtype Y₀)
        (coordinateScalarExtension cyclotomicClosure.subtype (R₀.comp H.subtype)))).Coprime
      (Nat.card (H ⧸ M)) := by
    rw [← hdim]
    exact hm
  have hdc : determinantLine
      (representation M (coordinateScalarExtension cyclotomicClosure.subtype Y₀)
        (coordinateScalarExtension cyclotomicClosure.subtype (R₀.comp H.subtype))) = 1 :=
    (determinantLine_equiv (representationCongr M eY eR)).symm.trans hdet
  obtain ⟨eRa⟩ := coefficient_return_equiv R hA σ (a.comp (QuotientGroup.mk' N)) ha
  obtain ⟨eYb⟩ := coefficient_return_equiv Y hH σ (b.comp (QuotientGroup.mk' M)) hb
  let eRah : Representation.Equiv
      (coordinateScalarExtension (cyclotomicClosure.subtype.comp σ.toRingHom)
        (R₀.comp H.subtype))
      (twistExtension M
        (coordinateScalarExtension cyclotomicClosure.subtype (R₀.comp H.subtype)) (a.comp qmap)) :=
    .mk eRa.toLinearEquiv (fun h => eRa.toIntertwiningMap.isIntertwining' (h : A))
  have hab : a.comp qmap = b := compatible_return_lines_eq M Y₀ (R₀.comp H.subtype)
    cyclotomicClosure.subtype (cyclotomicClosure.subtype.comp σ.toRingHom)
    (a.comp qmap) b eYb eRah hmc hdc
  refine ⟨a, ha, ?_⟩
  rw [← hab] at hb
  exact hb

end CommonReturn
end Feit.CoprimeMultiplicityGaloisR2
