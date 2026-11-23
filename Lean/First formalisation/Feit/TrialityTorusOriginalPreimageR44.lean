import Feit.TrialityTorusOriginalLowerR44
import Feit.CyclicJoiningSource
import Feit.VirtualCentralizerTheorem

/-! The original torus normalizer sits inside the actual upper group A.
Its literal pair stabilizer maps to H, and its odd-primary inverse image
maps to the canonical full lower quotient preimage used by cyclic joining.
The normal and primary equivalences are derived from the actual subgroup
inclusion, not supplied abstractly. The same theta and the same nonsplit
extension Y are transported with exact traces and value fields. The T1
intersection and supplement remain structural source obligations. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.TrialityTorusOriginalPreimageR44
open CharacterExtensions TrialityTorusOriginalLowerR44

variable {A : Type} [Group A] [Finite A] (S B : Subgroup A) [S.Normal]
  (T : Subgroup B) [T.Normal] (theta : Irr T)

abbrev originalLower : Subgroup A := (pairStabilizer T theta).map B.subtype
abbrev originalProjection : B →* A ⧸ S := (QuotientGroup.mk' S).comp B.subtype

local notation "H" => originalLower B T theta
local notation "pi" => originalProjection S B

variable (hintersection : pairStabilizer T theta ⊓ (originalProjection S B).ker = T)

def normalMap : T →* S.subgroupOf H where
  toFun t := ⟨⟨(t : B), ⟨t, (hintersection.ge t.property).1, rfl⟩⟩,
    by
      have ht := (hintersection.ge t.property).2
      change ((t : B) : A) ∈ S
      exact (QuotientGroup.eq_one_iff _).mp ht⟩
  map_one' := rfl
  map_mul' _ _ := rfl

include hintersection in
 theorem normalMap_bijective : Function.Bijective (normalMap S B T theta hintersection) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : S.subgroupOf H => ((z : H) : A)) h
  · intro x
    obtain ⟨b, hb, he⟩ := (x : H).property
    change (b : A) = ((x : H) : A) at he
    have ht : b ∈ T := by
      apply hintersection.le
      refine ⟨hb, ?_⟩
      change QuotientGroup.mk' S (b : A) = 1
      apply (QuotientGroup.eq_one_iff _).mpr
      rw [he]
      exact x.property
    refine ⟨⟨b, ht⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact he

def normalEquiv : T ≃* S.subgroupOf H :=
  MulEquiv.ofBijective (normalMap S B T theta hintersection)
    (normalMap_bijective S B T theta hintersection)

@[simp] theorem normalEquiv_val (t : T) :
    (((normalEquiv S B T theta hintersection t) : H) : A) = ((t : B) : A) := rfl

 theorem normalEquiv_symm_val (x : S.subgroupOf H) :
    (((normalEquiv S B T theta hintersection).symm x : T) : B).val = ((x : H) : A) := by
  exact congrArg (fun z : S.subgroupOf H => ((z : H) : A))
    ((normalEquiv S B T theta hintersection).apply_symm_apply x)

def originalTheta : Irr (S.subgroupOf H) :=
  VirtualFiberProduct.pullbackIrr (normalEquiv S B T theta hintersection).symm theta

@[simp] theorem originalTheta_field : (originalTheta S B T theta hintersection).field = theta.field :=
  VirtualCentralizer.pullbackIrr_field _ theta

variable (E3 : Subgroup (A ⧸ S))
local notation "P3" => primaryLower T theta pi E3
local notation "K3" => Subgroup.subgroupOf (quotientPreimage S E3) H

def primaryMap : P3 →* K3 where
  toFun b := ⟨⟨((b : B) : A), ⟨b, b.property.1, rfl⟩⟩, b.property.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

 theorem primaryMap_bijective : Function.Bijective (primaryMap S B T theta E3) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : K3 => ((z : H) : A)) h
  · intro x
    obtain ⟨b, hb, he⟩ := (x : H).property
    change (b : A) = ((x : H) : A) at he
    have hE : pi b ∈ E3 := by
      change QuotientGroup.mk' S (b : A) ∈ E3
      rw [he]
      exact x.property
    refine ⟨⟨b, hb, hE⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact he

def primaryEquiv : P3 ≃* K3 :=
  MulEquiv.ofBijective (primaryMap S B T theta E3)
    (primaryMap_bijective S B T theta E3)

@[simp] theorem primaryEquiv_val (b : P3) :
    (((primaryEquiv S B T theta E3 b) : H) : A) = ((b : B) : A) := rfl

 theorem primaryEquiv_symm_val (x : K3) :
    (((primaryEquiv S B T theta E3).symm x : P3) : B).val = ((x : H) : A) := by
  exact congrArg (fun z : K3 => ((z : H) : A))
    ((primaryEquiv S B T theta E3).apply_symm_apply x)

variable (hcover : S ⊔ originalLower B T theta = ⊤)

/-- This is exactly the source's lower preimage for the common quotient. -/
 theorem canonical_preimage :
    quotientPreimage (S.subgroupOf H)
      (E3.comap (commonQuotientEquiv S H hcover).toMonoidHom) = K3 :=
  CyclicJoining.lower_preimage_eq S H hcover E3

include hintersection in
/-- SAME nonsplit source extension, now on the literal lower quotient
preimage, with no new character or extension existence assumption. -/
theorem transport_same_lower_extension
    (Y : CharacterExtensions (T.subgroupOf P3)
      (normalCharacter T theta P3 (normal_le_primary T theta pi E3 hintersection))) :
    ∃ Y3 : OnPreimage (S.subgroupOf H) (originalTheta S B T theta hintersection)
        (E3.comap (commonQuotientEquiv S H hcover).toMonoidHom),
      Y3.val.field = Y.val.field ∧
      ∀ b : P3, Y3 ⟨⟨((b : B) : A), ⟨b, b.property.1, rfl⟩⟩,
        by
          rw [canonical_preimage S B T theta E3 hcover]
          exact b.property.2⟩ = Y b := by
  classical
  let Q3 := quotientPreimage (S.subgroupOf H)
    (E3.comap (commonQuotientEquiv S H hcover).toMonoidHom)
  let e : P3 ≃* Q3 := (primaryEquiv S B T theta E3).trans
    (MulEquiv.subgroupCongr (canonical_preimage S B T theta E3 hcover).symm)
  let Z := VirtualFiberProduct.pullbackIrr e.symm Y.val
  have hnormal (n : (S.subgroupOf H).subgroupOf Q3) :
      Z (n : Q3) = normalCharacter (S.subgroupOf H)
        (originalTheta S B T theta hintersection) Q3
        (le_quotientPreimage (S.subgroupOf H)
          (E3.comap (commonQuotientEquiv S H hcover).toMonoidHom)) n := by
    let x := e.symm (n : Q3)
    have hxcoord : ((x : B) : A) = (((n : Q3) : H) : A) := by
      exact congrArg (fun z : Q3 => ((z : H) : A)) (e.apply_symm_apply (n : Q3))
    have hx : (x : B) ∈ T := by
      apply hintersection.le
      refine ⟨x.property.1, ?_⟩
      change QuotientGroup.mk' S ((x : B) : A) = 1
      apply (QuotientGroup.eq_one_iff _).mpr
      rw [hxcoord]
      exact n.property
    rw [VirtualFiberProduct.pullbackIrr_apply]
    change Y.val x = _
    rw [Y.property ⟨x, hx⟩, normalCharacter_apply, normalCharacter_apply,
      originalTheta, VirtualFiberProduct.pullbackIrr_apply]
    apply congrArg theta
    apply Subtype.ext
    apply Subtype.ext
    exact hxcoord.trans (normalEquiv_symm_val S B T theta hintersection
      (Subgroup.subgroupOfEquivOfLe (le_quotientPreimage (S.subgroupOf H)
        (E3.comap (commonQuotientEquiv S H hcover).toMonoidHom)) n)).symm
  let Y3 : OnPreimage (S.subgroupOf H) (originalTheta S B T theta hintersection)
      (E3.comap (commonQuotientEquiv S H hcover).toMonoidHom) := ⟨Z, hnormal⟩
  refine ⟨Y3, VirtualCentralizer.pullbackIrr_field e.symm Y.val, ?_⟩
  intro b
  change Z (e b) = Y.val b
  rw [VirtualFiberProduct.pullbackIrr_apply, e.symm_apply_apply]


/-- Construct the original odd-primary extension from the same rational
inverter and then retain it on the canonical source subgroup. In particular
no extension, duality equation or abstract subgroup isomorphism is supplied. -/
theorem original_canonical_lower_odd_extension
    (j : B) (hinverter : ∀ t : T, conjugationAction T j t = t⁻¹)
    (hpi : pi j = 1)
    [IsCyclic (P3 ⧸ T.subgroupOf P3)]
    (hodd : Odd (Nat.card (P3 ⧸ T.subgroupOf P3)))
    (hBrauer : BrauerRealisationInput P3) :
    ∃ Y : CharacterExtensions (T.subgroupOf P3)
        (normalCharacter T theta P3 (normal_le_primary T theta pi E3 hintersection)),
      Y.val.field = theta.field ∧
    ∃ Y3 : OnPreimage (S.subgroupOf H) (originalTheta S B T theta hintersection)
        (E3.comap (commonQuotientEquiv S H hcover).toMonoidHom),
      Y3.val.field = theta.field ∧
      ∀ b : P3, Y3 ⟨⟨((b : B) : A), ⟨b, b.property.1, rfl⟩⟩,
        by
          rw [canonical_preimage S B T theta E3 hcover]
          exact b.property.2⟩ = Y b := by
  obtain ⟨Y, hY⟩ := original_lower_odd_extension T theta pi E3 j hinverter hpi
    hintersection hodd hBrauer
  obtain ⟨Y3, hfield, htrace⟩ :=
    transport_same_lower_extension S B T theta hintersection E3 hcover Y
  exact ⟨Y, hY, Y3, hfield.trans hY, htrace⟩

end Feit.TrialityTorusOriginalPreimageR44
