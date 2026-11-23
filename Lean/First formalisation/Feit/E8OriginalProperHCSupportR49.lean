import Feit.E8OriginalComponentCuspidalityR49
import Feit.E8SplitPrimeCuspidalTypesR48

/-! Original Step1 assembly. Every factor model belongs to the SAME Jordan
unipotent character of the actual centralizer and its actual adjoint image.
GM4.2.1 supplies the product models; the simple cuspidal classification is
used only after native fixed-vector transfer has proved factor cuspidality.
The retained rank/Bonnafe contradiction then proves noncuspidality of chi.
Finally, full HC support would give the SAME transported cuspidal character
by the raw self-induction identity. Its actual occurrence and irreducible
orthogonality contradict noncuspidality. No noncuspidality, proper support
or chi=the support character is assumed. All source dictionaries must be
attached to the original parameter and support; this is not a new root or
Harish-Chandra theory.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E8OriginalProperHCSupportR49
open E8SplitPrimeCuspidalTypesR48

/-- The precise published product model for a chosen actual simple factor.
The final field is the simple-group classification conditional on cusp,
not an assertion that the selected factor already is cuspidal. -/
structure FactorModel {A Z J : Type} [Group A] [AddCommGroup Z] [Module ℂ Z]
    (rhoA : Representation ℂ A Z) (Ua : J → Subgroup A) (c : Component) where
  G : Type
  H : Type
  V : Type
  W : Type
  I : Type
  [groupG : Group G]
  [groupH : Group H]
  [addV : AddCommGroup V]
  [moduleV : Module ℂ V]
  [addW : AddCommGroup W]
  [moduleW : Module ℂ W]
  rho : Representation ℂ G V
  tau : Representation ℂ H W
  [irreducibleTau : Representation.IsIrreducible tau]
  product : A ≃* G × H
  model : Representation.Equiv rhoA ((externalTensor rho tau).comp product.toMonoidHom)
  radicals : I → Subgroup G
  select : I → J
  radical_image : ∀ i, (Ua (select i)).map product.toMonoidHom =
    (radicals i).map (MonoidHom.inl G H)
  classification : (∀ i v, (∀ u : radicals i, rho (u : G) v = v) → v = 0) →
    CuspidalComponent c

attribute [instance] FactorModel.groupG FactorModel.groupH FactorModel.addV
  FactorModel.moduleV FactorModel.addW FactorModel.moduleW FactorModel.irreducibleTau

/-- Raw original Jordan, radical, adjoint-product and root-type inputs.
The centre-rank implication is the split-centre part of GM3.2.22; the cusp
implication is its SAME Jordan unipotent character. No factor cusp or
noncuspidality conclusion occurs among these fields. -/
structure Source {S : Type} [Group S] (chi : Irr S) (cuspidal : Set (Irr S)) where
  C : Type
  A : Type
  X : Type
  Z : Type
  J : Type
  [groupC : Group C]
  [groupA : Group A]
  [addX : AddCommGroup X]
  [moduleX : Module ℂ X]
  [addZ : AddCommGroup Z]
  [moduleZ : Module ℂ Z]
  pi : C →* A
  Uc : J → Subgroup C
  Ua : J → Subgroup A
  radical_image : ∀ j, (Uc j).map pi = Ua j
  jordan : Representation ℂ C X
  adjoint : Representation ℂ A Z
  central_model : Representation.Equiv jordan
    (WreathTensor.scalarTwist (1 : C →* ℂˣ) (adjoint.comp pi))
  jordan_cusp : chi ∈ cuspidal →
    ∀ j x, (∀ u : Uc j, jordan (u : C) x = x) → x = 0
  components : List Component
  centreRank : ℕ
  total_rank : centreRank + semisimpleRank components = 8
  centre_rank_of_cusp : chi ∈ cuspidal → centreRank = 0
  factors : ∀ c ∈ components, FactorModel adjoint Ua c
  nonidentity_full_rank : semisimpleRank components = 8 →
    ∃ n, components = nonidentityComponents n

attribute [instance] Source.groupC Source.groupA Source.addX Source.moduleX
  Source.addZ Source.moduleZ

/-- Native original Jordan-to-factor cuspidality supplies the actual type
classification input to the retained full-rank finite contradiction. -/
theorem original_character_not_cuspidal
    {S : Type} [Group S] (chi : Irr S) (cuspidal : Set (Irr S))
    (D : Source chi cuspidal) : chi ∉ cuspidal := by
  apply E8SplitPrimeCuspidalTypesR48.original_non_cuspidal
    chi cuspidal D.components D.centreRank D.total_rank D.nonidentity_full_rank
  intro hcusp
  refine ⟨D.centre_rank_of_cusp hcusp, ?_⟩
  intro c hc
  let F := D.factors c hc
  apply F.classification
  exact E8OriginalComponentCuspidalityR49.original_jordan_component_cuspidality
    D.pi D.Uc D.Ua D.radical_image D.jordan D.adjoint D.central_model
    (D.jordan_cusp hcusp) F.rho F.tau F.product F.model F.radicals F.select F.radical_image

private theorem irreducible_eq_of_occurrence
    {S : Type} [Group S] [Finite S] (chi lambda : Irr S)
    (hocc : characterInnerProduct (chi : S → ℂ) (lambda : S → ℂ) ≠ 0) :
    chi = lambda := by
  classical
  letI : Fintype S := Fintype.ofFinite S
  letI : Invertible (Nat.card S : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  letI : Representation.IsIrreducible chi.realization.representation := chi.realization.irreducible
  letI : Representation.IsIrreducible lambda.realization.representation := lambda.realization.irreducible
  have h := Representation.char_orthonormal
    lambda.realization.representation chi.realization.representation
  change characterInnerProduct chi.realization.character lambda.realization.character = _ at h
  by_contra hne
  have hn : ¬ Nonempty (Representation.Equiv
      chi.realization.representation lambda.realization.representation) := by
    rintro ⟨e⟩
    apply hne
    apply Subtype.ext
    rw [← Irr.realization_character chi, ← Irr.realization_character lambda]
    exact Representation.char_iso e
  rw [if_neg hn] at h
  exact hocc (by simpa only [Irr.realization_character] using h)

/-- The actual cuspidal support is proper. For hypothetical full support,
fullSupportCharacter is the SAME support character transported along the
full-Levi identification, and self_induction is literally R_G^G=id.
Orthogonality derives equality with chi; that equality is not an input. -/
theorem original_hc_support_proper
    {S I : Type} [Group S] [Finite S] (chi : Irr S) (cuspidal : Set (Irr S))
    (D : Source chi cuspidal) (base J : Finset I) (hJ : J ⊆ base)
    (hbase : base.card = 8) (P : Subgroup S) (induced : S → ℂ)
    (occurrence : characterInnerProduct (chi : S → ℂ) induced ≠ 0)
    (fullSupportCharacter : J = base → Irr S)
    (full_support_cuspidal : ∀ h : J = base, fullSupportCharacter h ∈ cuspidal)
    (self_induction : ∀ h : J = base, induced = (fullSupportCharacter h : S → ℂ))
    (simpleRepresentative : I → S)
    (representative_mem : ∀ i ∈ base, simpleRepresentative i ∈ P ↔ i ∈ J) :
    J ⊂ base ∧ J.card < 8 ∧ P ≠ ⊤ := by
  have hne : J ≠ base := by
    intro hfull
    have he : chi = fullSupportCharacter hfull :=
      irreducible_eq_of_occurrence chi (fullSupportCharacter hfull)
        (by simpa only [self_induction hfull] using occurrence)
    exact original_character_not_cuspidal chi cuspidal D
      (by rw [he]; exact full_support_cuspidal hfull)
  have hproper : J ⊂ base := lt_of_le_of_ne hJ hne
  refine ⟨hproper, ?_, ?_⟩
  · simpa only [hbase] using Finset.card_lt_card hproper
  · intro hP
    apply hne
    apply Finset.Subset.antisymm hJ
    intro i hi
    apply (representative_mem i hi).mp
    rw [hP]
    trivial

#check FactorModel
#check Source
#check original_character_not_cuspidal
#check original_hc_support_proper
end Feit.E8OriginalProperHCSupportR49
