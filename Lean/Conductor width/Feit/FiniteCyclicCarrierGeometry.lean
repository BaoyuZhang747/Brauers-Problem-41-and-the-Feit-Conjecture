import Feit.FiniteCyclicCarrierField
import Feit.CyclotomicLinearCharacter
import Feit.CyclotomicMatchedConstructor

/-! Genuine normal intersection, exact lower character field and scalar
action of the cyclic carrier. The geometry follows from actual generation
and the source properness hypothesis. -/

noncomputable section
namespace Feit.FiniteCyclicCarrier

variable {E : Type*} [Group E] [Finite E]
  (T Z : Subgroup E) [T.Normal] [Z.Normal] (h : E) (hZT : Z ≤ T)

def normalEquiv : (T ⊓ carrier Z h : Subgroup E) ≃*
    carrier Z (h ^ orderOf (QuotientGroup.mk' T h)) :=
  MulEquiv.subgroupCongr (by rw [inf_comm]; exact intersection Z h T hZT)

include hZT in
theorem geometry
    (hgen : Subgroup.zpowers (QuotientGroup.mk' T h) = ⊤)
    (hproper : carrier Z (h ^ orderOf (QuotientGroup.mk' T h)) < T)
    (hcentralizer : Subgroup.centralizer (T : Set E) ≤ Z) :
    MatchedPairGeometry T (carrier Z h) where
  normal := inferInstance
  centralizer_le := hcentralizer.trans (le_carrier Z h)
  factor := by
    intro x
    have hx : x ∈ T ⊔ carrier Z h := by rw [ambient_cover Z h T hgen]; trivial
    obtain ⟨t, ht, y, hy, he⟩ := Subgroup.mem_sup_of_normal_left.mp hx
    exact ⟨⟨t, ht⟩, ⟨y, hy⟩, he.symm⟩
  lower_proper := by rw [inf_comm, intersection Z h T hZT]; exact hproper

def normalLine (Y : carrier Z h →* ℂˣ) : (T ⊓ carrier Z h : Subgroup E) →* ℂˣ :=
  Y.comp (Subgroup.inclusion inf_le_right)

def alpha (Y : carrier Z h →* ℂˣ) :
    OrdinaryIrreducibleCharacter (T ⊓ carrier Z h : Subgroup E) :=
  OrdinaryIrreducibleCharacter.ofLinearCharacter (normalLine T Z h Y)

include hZT in
theorem alpha_field (Y : carrier Z h →* ℂˣ) :
    (alpha T Z h Y).field = valueField Z
      (Y.comp (Subgroup.inclusion (le_carrier Z h)))
      (Y (generator Z h) ^ orderOf (QuotientGroup.mk' T h)) := by
  change characterField (alpha T Z h Y).character = _
  have he : (alpha T Z h Y).character =
      (fun x => (powerLine Z h Y (orderOf (QuotientGroup.mk' T h)) x : ℂ)) ∘
        normalEquiv T Z h hZT := by
    funext x
    exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ x
  rw [he, characterField_comp_eq_of_surjective _ _ (normalEquiv T Z h hZT).surjective,
    powerLine_field]

theorem lower_affords (Y : carrier Z h →* ℂˣ)
    (x : (T ⊓ carrier Z h : Subgroup E)) :
    ((CyclotomicLinearCharacter.representation Y).character
      ⟨(x : E), x.property.2⟩ : ℂ) = (alpha T Z h Y).character x := by
  rw [CyclotomicLinearCharacter.character_coe]
  exact (OrdinaryIrreducibleCharacter.ofLinearCharacter_character (normalLine T Z h Y) x).symm

variable (ν : Z →* ℂˣ) (c : ℂˣ)
  (hinv : ∀ z : Z, ν (conjugationAction Z h z) = ν z)
  (hpower : ∀ j : ℕ, ∀ hj : h ^ j ∈ Z, c ^ j = ν ⟨h ^ j, hj⟩)

include hZT in
theorem alpha_line_field :
    (alpha T Z h (line Z h ν c hinv hpower)).field =
      valueField Z ν (c ^ orderOf (QuotientGroup.mk' T h)) := by
  rw [alpha_field T Z h hZT, line_generator]
  congr 1
  apply MonoidHom.ext
  exact line_subgroup Z h ν c hinv hpower

theorem lower_scalar (z : Z) (v : Fin 1 → cyclotomicClosure) :
    CyclotomicLinearCharacter.representation (line Z h ν c hinv hpower)
      (Subgroup.inclusion (le_carrier Z h) z) v =
        (LinearCharacterGalois.closure ν z : cyclotomicClosure) • v := by
  rw [CyclotomicLinearCharacter.representation_apply]
  congr 1
  apply Subtype.ext
  rw [LinearCharacterGalois.closure_coe, LinearCharacterGalois.closure_coe, line_subgroup]

end Feit.FiniteCyclicCarrier
