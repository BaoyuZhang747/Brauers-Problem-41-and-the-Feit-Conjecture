import Feit.OrdinaryVirtualExpansionR2
import Feit.RestrictionSelectionDomainR2

/-! Rationality and invariance of an intrinsically selected lower character.

The restriction is an actual representation on the original intersection.
Its integral character expansion is constructed, and its multiplicity is the
actual intertwiner dimension, equal to the literal character pairing.
The degree-type predicate is retained throughout.

This general implication does not assert the existence or uniqueness supplied
by a block-theoretic theorem. In a Navarro--Spaeth application that input still
requires all genuine stable-block, covering-block and defect-group hypotheses.
No lower-character rationality, invariance or expansion is assumed. -/

noncomputable section
namespace Feit.RestrictionSelectedRationalR2

variable {E : Type} [Group E] [Finite E] (T H : Subgroup E)

def representation (ρ : Irr T) :
    Representation ℂ (T ⊓ H : Subgroup E) (Fin ρ.realization.dimension → ℂ) :=
  ρ.realization.representation.comp (Subgroup.inclusion inf_le_left)

def virtualCharacter (ρ : Irr T) : VirtualCharacter (T ⊓ H : Subgroup E) :=
  OrdinaryVirtualExpansionR2.character (representation T H ρ)

@[simp] theorem virtualCharacter_values (ρ : Irr T) :
    VirtualCharacter.character (virtualCharacter T H ρ) =
      RestrictionSelectionDomainR2.restrictionValues T H ρ := by
  rw [virtualCharacter, OrdinaryVirtualExpansionR2.character_values]
  funext m
  exact congrFun ρ.realization_character ⟨m.val, m.property.1⟩

/-- The actual natural-number restriction multiplicity. -/
def multiplicity (ρ : Irr T) (ψ : Irr (T ⊓ H : Subgroup E)) : ℕ :=
  Module.finrank ℂ (Representation.IntertwiningMap
    ψ.realization.representation (representation T H ρ))

@[simp] theorem virtualCharacter_coefficient (ρ : Irr T)
    (ψ : Irr (T ⊓ H : Subgroup E)) :
    virtualCharacter T H ρ ψ = (multiplicity T H ρ ψ : ℤ) :=
  OrdinaryVirtualExpansionR2.coefficient_eq_hom_finrank _ _

theorem multiplicity_pairing (ρ : Irr T) (ψ : Irr (T ⊓ H : Subgroup E)) :
    characterInnerProduct (ψ : (T ⊓ H : Subgroup E) → ℂ)
      (RestrictionSelectionDomainR2.restrictionValues T H ρ) =
        (multiplicity T H ρ ψ : ℂ) := by
  rw [← virtualCharacter_values T H ρ, VirtualCharacter.coefficient_eq_pairing,
    virtualCharacter_coefficient]
  simp

theorem virtualCharacter_rational (ρ : Irr T) (hrational : ρ.field = ⊥) :
    VirtualCharacter.RationalValuesR2 (virtualCharacter T H ρ) := by
  intro m
  rw [virtualCharacter_values]
  have hm : ρ ⟨m.val, m.property.1⟩ ∈ (⊥ : IntermediateField ℚ ℂ) :=
    hrational ▸ mem_characterField ρ ⟨m.val, m.property.1⟩
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hm
  exact ⟨q, hq.symm⟩

/-- Actual odd multiplicity and actual degree-type uniqueness imply
rationality, using the constructed integral trace and coefficient action. -/
theorem selected_field_eq_bot (ρ : Irr T) (hrational : ρ.field = ⊥)
    (hM : BrauerRealisationInput (T ⊓ H : Subgroup E))
    (degreeType : ℕ → Prop) (ψ : Irr (T ⊓ H : Subgroup E))
    (hodd : Odd (multiplicity T H ρ ψ)) (hdegree : degreeType ψ.degree)
    (hunique : ∀ η, Odd (multiplicity T H ρ η) → degreeType η.degree → η = ψ) :
    ψ.field = ⊥ := by
  apply VirtualCharacter.odd_multiplicity_degree_field_eq_bot_r2
    hM (virtualCharacter T H ρ) (virtualCharacter_rational T H ρ hrational)
    degreeType ψ
  · rw [virtualCharacter_coefficient]
    exact hodd.natCast
  · exact hdegree
  · intro η hη hd
    rw [virtualCharacter_coefficient, Int.odd_coe_nat] at hη
    exact hunique η hη hd

variable [T.Normal]

theorem multiplicity_conjugate (ρ : Irr T)
    (hinv : ∀ h : H, ∀ t : T, ρ (conjugationAction T h.val t) = ρ t)
    (h : H) (ψ : Irr (T ⊓ H : Subgroup E)) :
    multiplicity T H ρ
      (Irr.domainConjugate (CoprimeMultiplicitySourceGeometryR2.intersectionAction T H h) ψ) =
        multiplicity T H ρ ψ := by
  have he := RestrictionSelectionDomainR2.restriction_coefficient_conjugate
    T H ρ hinv (virtualCharacter T H ρ) (virtualCharacter_values T H ρ) h ψ
  simpa only [virtualCharacter_coefficient, Int.natCast_inj] using he

theorem selected_values_fixed (ρ : Irr T)
    (hinv : ∀ h : H, ∀ t : T, ρ (conjugationAction T h.val t) = ρ t)
    (degreeType : ℕ → Prop) (ψ : Irr (T ⊓ H : Subgroup E))
    (hodd : Odd (multiplicity T H ρ ψ)) (hdegree : degreeType ψ.degree)
    (hunique : ∀ η, Odd (multiplicity T H ρ η) → degreeType η.degree → η = ψ)
    (h : H) (m : (T ⊓ H : Subgroup E)) :
    ψ (CoprimeMultiplicitySourceGeometryR2.intersectionAction T H h m) = ψ m := by
  apply UniqueSelectedIrrR2.domain_values_fixed
    (fun η => Odd (multiplicity T H ρ η) ∧ degreeType η.degree) ψ
    ⟨hodd, hdegree⟩ (fun η hη => hunique η hη.1 hη.2)
  intro η hη
  simpa only [multiplicity_conjugate T H ρ hinv, Irr.degree_domainConjugate_r2] using hη

/-- Rationality and domain invariance of the same selected actual lower
character, with no integral expansion premise. -/
theorem selected_rational_invariant (ρ : Irr T) (hrational : ρ.field = ⊥)
    (hinv : ∀ h : H, ∀ t : T, ρ (conjugationAction T h.val t) = ρ t)
    (hM : BrauerRealisationInput (T ⊓ H : Subgroup E))
    (degreeType : ℕ → Prop) (ψ : Irr (T ⊓ H : Subgroup E))
    (hodd : Odd (multiplicity T H ρ ψ)) (hdegree : degreeType ψ.degree)
    (hunique : ∀ η, Odd (multiplicity T H ρ η) → degreeType η.degree → η = ψ) :
    ψ.field = ⊥ ∧ ∀ h : H, ∀ m : (T ⊓ H : Subgroup E),
      ψ (CoprimeMultiplicitySourceGeometryR2.intersectionAction T H h m) = ψ m :=
  ⟨selected_field_eq_bot T H ρ hrational hM degreeType ψ hodd hdegree hunique,
    selected_values_fixed T H ρ hinv degreeType ψ hodd hdegree hunique⟩

/-- The prescribed extension supplies the ambient invariance. The only
selection input is unique odd multiplicity within the actual degree type. -/
theorem exists_unique_selected_of_extension (ρ : Irr T) (X : Irr E)
    (hX : ∀ t : T, X t.val = ρ t) (hrational : ρ.field = ⊥)
    (hM : BrauerRealisationInput (T ⊓ H : Subgroup E)) (degreeType : ℕ → Prop)
    (hselection : ∃! ψ : Irr (T ⊓ H : Subgroup E),
      Odd (multiplicity T H ρ ψ) ∧ degreeType ψ.degree) :
    ∃! ψ : Irr (T ⊓ H : Subgroup E),
      (Odd (multiplicity T H ρ ψ) ∧ degreeType ψ.degree) ∧
      ψ.field = ⊥ ∧ ∀ h : H, ∀ m : (T ⊓ H : Subgroup E),
        ψ (CoprimeMultiplicitySourceGeometryR2.intersectionAction T H h m) = ψ m := by
  obtain ⟨ψ, hψ, hu⟩ := hselection
  refine ⟨ψ, ⟨hψ, ?_⟩, ?_⟩
  · exact selected_rational_invariant T H ρ hrational
      (RestrictionSelectionDomainR2.invariant_of_extension T H ρ X hX)
      hM degreeType ψ hψ.1 hψ.2 (fun η ho hd => hu η ⟨ho, hd⟩)
  · intro η hη
    exact hu η hη.1

end Feit.RestrictionSelectedRationalR2
