import Feit.CentralDefectOuterPreimageR2
import Feit.CentralDefectCentralizerGeometryR2

/-! Source central_defect.tex71–84: a Sylow 2-subgroup in the actual finite
determinant-one operator group gives E=TQ. The quotient E/T is a 2-group,
the original faithful representation is retained, and the actual induced
action is the full inverse image of the prescribed outer 2-subgroup B.
No block or defect-group existence is asserted. -/

noncomputable section
namespace Feit.CentralDefectSylowCoverR2

variable {T V : Type} [Group T] [Finite T] [Group.IsPerfect T]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (χ : Irr T) (R : Representation ℂ T V) [Representation.IsIrreducible R]
  (hχ : ∀ t, R.character t = χ t) (hfaithful : Function.Injective R)
  (B : Subgroup (MulAut T ⧸ innerAutomorphisms T))

abbrev E0 := CentralDefectOuterPreimageR2.E0 χ R hχ hfaithful B
abbrev originalNormal := CentralDefectOuterPreimageR2.normal χ R hχ hfaithful B

/-- An actual Sylow subgroup of the already constructed finite operator group. -/
def sylow : Sylow 2 (E0 χ R hχ hfaithful B) := Sylow.nonempty.some

/-- The source group is literally the product of the original normal group
with the selected Sylow subgroup. -/
def ambientSubgroup : Subgroup (E0 χ R hχ hfaithful B) :=
  originalNormal χ R hχ hfaithful B ⊔ (sylow χ R hχ hfaithful B : Subgroup _)

abbrev Ambient := ambientSubgroup χ R hχ hfaithful B
abbrev normal : Subgroup (Ambient χ R hχ hfaithful B) :=
  (originalNormal χ R hχ hfaithful B).subgroupOf (ambientSubgroup χ R hχ hfaithful B)

def normalEquiv : T ≃* normal χ R hχ hfaithful B :=
  (CentralDefectOuterPreimageR2.normalEquiv χ R hχ hfaithful B).trans
    (Subgroup.subgroupOfEquivOfLe (show originalNormal χ R hχ hfaithful B ≤
      ambientSubgroup χ R hχ hfaithful B from le_sup_left)).symm

def embedding : T →* Ambient χ R hχ hfaithful B :=
  (normal χ R hχ hfaithful B).subtype.comp (normalEquiv χ R hχ hfaithful B).toMonoidHom

instance normal_isPerfect : Group.IsPerfect (normal χ R hχ hfaithful B) :=
  Group.IsPerfect.ofSurjective (f := (normalEquiv χ R hχ hfaithful B).toMonoidHom)
    (normalEquiv χ R hχ hfaithful B).surjective

theorem embedding_injective : Function.Injective (embedding χ R hχ hfaithful B) :=
  Subtype.val_injective.comp (normalEquiv χ R hχ hfaithful B).injective

def representation : Representation ℂ (Ambient χ R hχ hfaithful B) V :=
  (FaithfulInvariantOperatorGroupR2.representation χ R hχ).comp
    ((CentralDefectOuterPreimageR2.operatorPreimage χ R hχ hfaithful B).subtype.comp
      (ambientSubgroup χ R hχ hfaithful B).subtype)

@[simp] theorem representation_embedding (t : T) :
    representation χ R hχ hfaithful B (embedding χ R hχ hfaithful B t) = R t :=
  FaithfulInvariantOperatorGroupR2.representation_embedding χ R hχ t

theorem representation_comp_embedding :
    (representation χ R hχ hfaithful B).comp (embedding χ R hχ hfaithful B) = R :=
  MonoidHom.ext (representation_embedding χ R hχ hfaithful B)

instance normal_restriction_irreducible : Representation.IsIrreducible
    ((representation χ R hχ hfaithful B).comp (normal χ R hχ hfaithful B).subtype) := by
  have he : (((representation χ R hχ hfaithful B).comp (normal χ R hχ hfaithful B).subtype).comp
      (normalEquiv χ R hχ hfaithful B).toMonoidHom) = R :=
    representation_comp_embedding χ R hχ hfaithful B
  let : Representation.IsIrreducible
    (((representation χ R hχ hfaithful B).comp (normal χ R hχ hfaithful B).subtype).comp
      (normalEquiv χ R hχ hfaithful B).toMonoidHom) := he.symm ▸ inferInstance
  exact WreathTensor.irreducible_of_comp _ (normalEquiv χ R hχ hfaithful B).toMonoidHom

theorem representation_injective : Function.Injective (representation χ R hχ hfaithful B) :=
  (FaithfulInvariantOperatorGroupR2.representation_injective χ R hχ).comp
    (Subtype.val_injective.comp Subtype.val_injective)

theorem determinant_one (g : Ambient χ R hχ hfaithful B) :
    InvariantCharacterIntertwiners.determinant g.val.val.val = 1 :=
  FaithfulInvariantOperatorGroupR2.determinant_one χ R hχ g.val.val

theorem quotient_isTwoGroup :
    IsPGroup 2 ((Ambient χ R hχ hfaithful B) ⧸ normal χ R hχ hfaithful B) :=
  SylowSupplementR2.supplement_quotient_isPGroup
    (originalNormal χ R hχ hfaithful B) (sylow χ R hχ hfaithful B)

def action : Ambient χ R hχ hfaithful B →* CentralDefectOuterPreimageR2.automorphisms B :=
  (CentralDefectOuterPreimageR2.action χ R hχ hfaithful B).domRestrict
    (ambientSubgroup χ R hχ hfaithful B)

theorem action_surjective
    (hB : B ≤ (SelectorStabilizerGeometryR2.automorphisms χ).map (outerAutomorphismMap T))
    (hBtwo : IsPGroup 2 B) : Function.Surjective (action χ R hχ hfaithful B) :=
  SylowSupplementR2.supplement_action_surjective
    (CentralDefectOuterPreimageR2.action χ R hχ hfaithful B)
    (CentralDefectOuterPreimageR2.action_surjective χ R hχ hfaithful B hB)
    (originalNormal χ R hχ hfaithful B) (CentralDefectOuterPreimageR2.inner B)
    (CentralDefectOuterPreimageR2.normal_map_action χ R hχ hfaithful B)
    (CentralDefectOuterPreimageR2.outerQuotient_isPGroup B 2 hBtwo)
    (sylow χ R hχ hfaithful B)

theorem normalEquiv_conjugation (g : Ambient χ R hχ hfaithful B) (t : T) :
    conjugationAction (normal χ R hχ hfaithful B) g (normalEquiv χ R hχ hfaithful B t) =
      normalEquiv χ R hχ hfaithful B ((action χ R hχ hfaithful B g : MulAut T) t) := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  change g.val.val * FaithfulInvariantOperatorGroupR2.embedding χ R hχ t * (g.val.val)⁻¹ =
    FaithfulInvariantOperatorGroupR2.embedding χ R hχ
      (FaithfulInvariantOperatorGroupR2.action χ R hχ hfaithful g.val.val t)
  have he : conjugationAction (FaithfulInvariantOperatorGroupR2.normal χ R hχ)
      g.val.val (FaithfulInvariantOperatorGroupR2.normalEquiv χ R hχ hfaithful t) =
      FaithfulInvariantOperatorGroupR2.normalEquiv χ R hχ hfaithful
        (FaithfulInvariantOperatorGroupR2.action χ R hχ hfaithful g.val.val t) := by
    exact (MulEquiv.apply_symm_apply (FaithfulInvariantOperatorGroupR2.normalEquiv χ R hχ hfaithful)
      (conjugationAction (FaithfulInvariantOperatorGroupR2.normal χ R hχ)
        g.val.val (FaithfulInvariantOperatorGroupR2.normalEquiv χ R hχ hfaithful t))).symm
  exact congrArg Subtype.val he

/-- Exact source action image, transported to the original group T. -/
theorem conjugationImage_eq_full_preimage
    (hB : B ≤ (SelectorStabilizerGeometryR2.automorphisms χ).map (outerAutomorphismMap T))
    (hBtwo : IsPGroup 2 B) :
    (conjugationImage (normal χ R hχ hfaithful B)).map
      (MulAut.congr (normalEquiv χ R hχ hfaithful B).symm).toMonoidHom =
        B.comap (outerAutomorphismMap T) := by
  apply conjugationImage_map_congr_of_surjective
    (normal χ R hχ hfaithful B) (normalEquiv χ R hχ hfaithful B).symm
    (CentralDefectOuterPreimageR2.automorphisms B) (action χ R hχ hfaithful B)
    (action_surjective χ R hχ hfaithful B hB hBtwo)
  intro g n
  obtain ⟨t, rfl⟩ := (normalEquiv χ R hχ hfaithful B).surjective n
  rw [normalEquiv_conjugation, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]

theorem centralizer_le_center :
    Subgroup.centralizer (normal χ R hχ hfaithful B : Set (Ambient χ R hχ hfaithful B)) ≤
      Subgroup.center (Ambient χ R hχ hfaithful B) := by
  intro c hc
  have hcfull : c.val.val ∈ Subgroup.centralizer
      (FaithfulInvariantOperatorGroupR2.normal χ R hχ :
        Set (FaithfulInvariantOperatorGroupR2.Operators χ R hχ)) := by
    rintro x ⟨t, rfl⟩
    have h := hc (embedding χ R hχ hfaithful B t)
      (normalEquiv χ R hχ hfaithful B t).property
    exact congrArg (fun g : Ambient χ R hχ hfaithful B => g.val.val) h
  have hz := FaithfulInvariantOperatorGroupR2.centralizer_le_center χ R hχ hfaithful hcfull
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply Subtype.ext
  apply Subtype.ext
  exact Subgroup.mem_center_iff.mp hz g.val.val

/-- The source's center-order-two hypothesis makes the entire centralizer
a 2-group; its centrality was proved above from the faithful operators. -/
theorem centralizer_isTwoGroup (hZ : Nat.card (Subgroup.center T) = 2) :
    IsPGroup 2 (Subgroup.centralizer
      (normal χ R hχ hfaithful B : Set (Ambient χ R hχ hfaithful B))) := by
  apply CentralDefectCentralizerGeometryR2.centralizer_isPGroup
    (normal χ R hχ hfaithful B) 2 (quotient_isTwoGroup χ R hχ hfaithful B)
  have hz : IsPGroup 2 (Subgroup.center T) := IsPGroup.of_card (n := 1) (by simpa using hZ)
  exact hz.of_equiv (Subgroup.centerCongr (normalEquiv χ R hχ hfaithful B))

end Feit.CentralDefectSylowCoverR2
