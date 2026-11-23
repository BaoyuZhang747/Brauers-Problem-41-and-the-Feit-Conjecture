import Feit.CyclotomicMatchedConstructor
import Feit.CharacterTransport
import Feit.VirtualFiberProductTransport
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Literal source subgroup and character coordinates for `fin:coprime-multiplicity`.
All matched geometry and quotient identifications are derived from E = T H. -/
noncomputable section
namespace Feit.CoprimeMultiplicitySourceGeometryR2

variable {E : Type*} [Group E] (T H : Subgroup E) [T.Normal]

/-- The source intersection, viewed as a normal subgroup of H. -/
def intersectionEquiv : T.subgroupOf H ≃* (T ⊓ H : Subgroup E) where
  toFun x := ⟨x.val.val, x.property, x.val.property⟩
  invFun x := ⟨⟨x.val, x.property.2⟩, x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

omit [T.Normal] in
@[simp] theorem intersectionEquiv_coe (x : T.subgroupOf H) :
    (intersectionEquiv T H x : E) = x.val.val := rfl

/-- The literal conjugation action of H on T intersect H. -/
def intersectionAction : H →* MulAut (T ⊓ H : Subgroup E) :=
  ((MulAut.congr (intersectionEquiv T H)).toMonoidHom.comp
    (conjugationAction (T.subgroupOf H)))

@[simp] theorem intersectionAction_coe (h : H) (x : (T ⊓ H : Subgroup E)) :
    (intersectionAction T H h x : E) = h.val * x.val * h.val⁻¹ := rfl

theorem factor (hTH : T ⊔ H = ⊤) (g : E) :
    ∃ t : T, ∃ h : H, g = (t : E) * (h : E) := by
  have hg : g ∈ T ⊔ H := hTH.symm ▸ Subgroup.mem_top g
  obtain ⟨t, ht, h, hh, he⟩ := Subgroup.mem_sup_of_normal_left.mp hg
  exact ⟨⟨t,ht⟩, ⟨h,hh⟩, he.symm⟩

/-- All subgroup clauses of the matched pair follow from the source hypotheses. -/
theorem geometry (hTH : T ⊔ H = ⊤)
    (hC : Subgroup.centralizer (T : Set E) ≤ H) (hM : T ⊓ H < T) :
    MatchedPairGeometry T H where
  normal := inferInstance
  centralizer_le := hC
  factor := factor T H hTH
  lower_proper := hM

theorem lower_lt_top (hTH : T ⊔ H = ⊤)
    (hC : Subgroup.centralizer (T : Set E) ≤ H) (hM : T ⊓ H < T) : H < ⊤ :=
  (geometry T H hTH hC hM).supplement_lt_top

/-- Restriction of the actual ambient quotient map to H. -/
def quotientMap : H →* E ⧸ T := (QuotientGroup.mk' T).comp H.subtype

@[simp] theorem quotientMap_ker : (quotientMap T H).ker = T.subgroupOf H := by
  ext h
  exact QuotientGroup.eq_one_iff h.val

theorem quotientMap_surjective (hTH : T ⊔ H = ⊤) :
    Function.Surjective (quotientMap T H) := by
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective T q
  obtain ⟨t, h, rfl⟩ := factor T H hTH g
  refine ⟨h, ?_⟩
  change QuotientGroup.mk' T h.val = QuotientGroup.mk' T (t.val * h.val)
  have ht : QuotientGroup.mk' T t.val = 1 := (QuotientGroup.eq_one_iff t.val).mpr t.property
  rw [map_mul, ht, one_mul]

/-- The actual second-isomorphism identification in the source. -/
def quotientEquiv (hTH : T ⊔ H = ⊤) : H ⧸ T.subgroupOf H ≃* E ⧸ T :=
  (QuotientGroup.quotientMulEquivOfEq (quotientMap_ker T H).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (quotientMap T H) (quotientMap_surjective T H hTH))

@[simp] theorem quotientEquiv_mk (hTH : T ⊔ H = ⊤) (h : H) :
    quotientEquiv T H hTH (QuotientGroup.mk' (T.subgroupOf H) h) =
      QuotientGroup.mk' T h.val := rfl

theorem quotient_card (hTH : T ⊔ H = ⊤) :
    Nat.card (E ⧸ T) = Nat.card (H ⧸ T.subgroupOf H) :=
  Nat.card_congr (quotientEquiv T H hTH).symm.toEquiv

theorem quotient_isPGroup (hTH : T ⊔ H = ⊤) (p : ℕ)
    (hp : IsPGroup p (H ⧸ T.subgroupOf H)) : IsPGroup p (E ⧸ T) :=
  hp.of_surjective (quotientEquiv T H hTH).toMonoidHom (quotientEquiv T H hTH).surjective

/-- The original irreducible character on the normal copy of the intersection. -/
def lowerCharacter (ψ : OrdinaryIrreducibleCharacter (T ⊓ H : Subgroup E)) :
    OrdinaryIrreducibleCharacter (T.subgroupOf H) := ψ.pullbackOfEquiv (intersectionEquiv T H)

omit [T.Normal] in
@[simp] theorem lowerCharacter_apply (ψ : OrdinaryIrreducibleCharacter (T ⊓ H : Subgroup E))
    (x : T.subgroupOf H) : (lowerCharacter T H ψ).character x =
      ψ.character (intersectionEquiv T H x) := rfl

omit [T.Normal] in
@[simp] theorem lowerCharacter_field (ψ : OrdinaryIrreducibleCharacter (T ⊓ H : Subgroup E)) :
    (lowerCharacter T H ψ).field = ψ.field :=
  OrdinaryIrreducibleCharacter.pullback_field ψ _ (intersectionEquiv T H).surjective

theorem lowerCharacter_invariant (ψ : OrdinaryIrreducibleCharacter (T ⊓ H : Subgroup E))
    (hinv : ∀ h : H, ∀ x : (T ⊓ H : Subgroup E), ψ.character (intersectionAction T H h x) = ψ.character x)
    (h : H) (x : T.subgroupOf H) :
    (lowerCharacter T H ψ).character (conjugationAction (T.subgroupOf H) h x) =
      (lowerCharacter T H ψ).character x := by
  exact hinv h (intersectionEquiv T H x)

variable [Finite E]

omit [T.Normal] in
/-- Multiplicity is unchanged by the literal intersection-coordinate equivalence. -/
theorem lower_pairing (ψ : OrdinaryIrreducibleCharacter (T ⊓ H : Subgroup E))
    (ρ : OrdinaryIrreducibleCharacter T) :
    characterInnerProduct (lowerCharacter T H ψ).character
      (fun x : T.subgroupOf H => ρ.character ⟨x.val.val, x.property⟩) =
      characterInnerProduct ψ.character (fun x : (T ⊓ H : Subgroup E) => ρ.character ⟨x.val, x.property.1⟩) :=
  VirtualFiberProduct.pairing_comp_equiv (intersectionEquiv T H) ψ.character
    (fun x : (T ⊓ H : Subgroup E) => ρ.character ⟨x.val,x.property.1⟩)

omit [T.Normal] in
/-- The prescribed ambient R has the required irreducible normal restriction. -/
theorem prescribed_normal_irreducible (R : OrdinaryIrreducibleCharacter E)
    (ρ : OrdinaryIrreducibleCharacter T)
    (hR : ∀ t : T, R.character t.val = ρ.character t) :
    Representation.IsIrreducible (R.representation.comp T.subtype) := by
  let : Representation.IsIrreducible ρ.representation := ρ.irreducible
  apply MatchedTensorNormal.isIrreducible_of_character_eq ρ.representation
  exact funext (fun t => (hR t).symm)

omit [T.Normal] in
/-- The actual restriction pairing supplied to the Hom normalization theorem. -/
theorem prescribed_pairing (R : OrdinaryIrreducibleCharacter E)
    (ρ : OrdinaryIrreducibleCharacter T)
    (ψ : OrdinaryIrreducibleCharacter (T ⊓ H : Subgroup E))
    (hR : ∀ t : T, R.character t.val = ρ.character t) :
    characterInnerProduct (lowerCharacter T H ψ).character
      (Representation.character ((R.representation.comp H.subtype).comp (T.subgroupOf H).subtype)) =
      characterInnerProduct ψ.character (fun x : (T ⊓ H : Subgroup E) => ρ.character ⟨x.val,x.property.1⟩) := by
  rw [← lower_pairing T H ψ ρ]
  congr 1
  exact funext (fun x => hR ⟨x.val.val,x.property⟩)

end Feit.CoprimeMultiplicitySourceGeometryR2
