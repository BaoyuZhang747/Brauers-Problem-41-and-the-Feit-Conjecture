import Feit.CyclicNormCandidate
import Feit.CyclotomicLinearCharacter
import Feit.CyclotomicMatchedConstructor

/-! Exact matched geometry, lower normal character and shared centralizer
scalar of the constructed carrier. No Galois return or field equality of an
upper character is included as a geometric premise. -/

noncomputable section
namespace Feit.CyclicNormMatching.Candidate

variable {A : Type*} [Group A] [Finite A] {N : Subgroup A} [N.Normal]
    {φ : A} {a B m p : ℕ} [NeZero B] [NeZero p] {j : Fin (2 ^ a)}
    (D : Candidate N φ a B m p j)
    (hcomp : N.IsComplement' (Subgroup.zpowers φ)) (horder : orderOf φ = 2 ^ a * m)

include hcomp horder in
theorem geometry : MatchedPairGeometry N (CyclicNormCarrier.carrier D.subgroup D.lift) where
  normal := inferInstance
  centralizer_le := D.centralizer_le.trans (CyclicNormCarrier.le_carrier D.subgroup D.lift)
  factor := by
    intro x
    have hx : x ∈ N ⊔ CyclicNormCarrier.carrier D.subgroup D.lift := by
      rw [D.cover hcomp horder]
      trivial
    obtain ⟨n, hn, h, hh, he⟩ := Subgroup.mem_sup_of_normal_left.mp hx
    exact ⟨⟨n, hn⟩, ⟨h, hh⟩, he.symm⟩
  lower_proper := by rw [D.intersection hcomp horder]; exact D.proper

def normalEquiv : (N ⊓ CyclicNormCarrier.carrier D.subgroup D.lift : Subgroup A) ≃* D.subgroup :=
  MulEquiv.subgroupCongr (D.intersection hcomp horder)

def lowerLine : (N ⊓ CyclicNormCarrier.carrier D.subgroup D.lift : Subgroup A) →* ℂˣ :=
  D.beta.comp (D.normalEquiv hcomp horder).toMonoidHom

def alpha : OrdinaryIrreducibleCharacter
    (N ⊓ CyclicNormCarrier.carrier D.subgroup D.lift : Subgroup A) :=
  OrdinaryIrreducibleCharacter.ofLinearCharacter (D.lowerLine hcomp horder)

theorem alpha_field : (D.alpha hcomp horder).field = cyclotomicField (B * p) := by
  change characterField (D.alpha hcomp horder).character = _
  have he : (D.alpha hcomp horder).character =
      (fun x => (D.beta x : ℂ)) ∘ (D.normalEquiv hcomp horder) := by
    funext x
    exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ x
  rw [he, characterField_comp_eq_of_surjective _ _ (D.normalEquiv hcomp horder).surjective]
  exact D.field

theorem line_normal (x : (N ⊓ CyclicNormCarrier.carrier D.subgroup D.lift : Subgroup A)) :
    D.line hcomp horder ⟨(x : A), x.property.2⟩ = D.lowerLine hcomp horder x := by
  exact D.line_subgroup hcomp horder (D.normalEquiv hcomp horder x)

theorem lower_affords (x : (N ⊓ CyclicNormCarrier.carrier D.subgroup D.lift : Subgroup A)) :
    ((CyclotomicLinearCharacter.representation (D.line hcomp horder)).character
      ⟨(x : A), x.property.2⟩ : ℂ) = (D.alpha hcomp horder).character x := by
  rw [CyclotomicLinearCharacter.character_coe, D.line_normal hcomp horder]
  exact (OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ x).symm

def scalarCharacter : Subgroup.centralizer (N : Set A) →* cyclotomicClosureˣ :=
  (LinearCharacterGalois.closure D.beta).comp (Subgroup.inclusion D.centralizer_le)

theorem lower_scalar (d : Subgroup.centralizer (N : Set A)) (v : Fin 1 → cyclotomicClosure) :
    CyclotomicLinearCharacter.representation (D.line hcomp horder)
      ⟨(d : A), (D.geometry hcomp horder).centralizer_le d.property⟩ v =
        (D.scalarCharacter d : cyclotomicClosure) • v := by
  rw [CyclotomicLinearCharacter.representation_apply]
  congr 1
  apply Subtype.ext
  rw [LinearCharacterGalois.closure_coe]
  change _ = ((LinearCharacterGalois.closure D.beta
    ⟨(d : A), D.centralizer_le d.property⟩ : cyclotomicClosure) : ℂ)
  rw [LinearCharacterGalois.closure_coe]
  change (D.line hcomp horder _ : ℂ) = (D.beta ⟨(d : A), D.centralizer_le d.property⟩ : ℂ)
  exact congrArg (fun z : ℂˣ => (z : ℂ))
    (D.line_subgroup hcomp horder ⟨(d : A), D.centralizer_le d.property⟩)

end Feit.CyclicNormMatching.Candidate
