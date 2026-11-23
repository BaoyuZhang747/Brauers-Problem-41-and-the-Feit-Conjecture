import Feit.LadischReplacementInput

/-!
# Actual characters transported into the Ladisch replacement

The original intermediate subgroup is recovered from its quotient image.
The published correspondence then constructs actual ordinary characters on
the replacement intermediate subgroup and on the whole replacement group.
The restriction multiplicity is unchanged, and ambient invariance follows
from that positive homogeneous restriction, not from an extra input.
-/

noncomputable section
namespace Feit.LadischReplacement

open NormalInductionCriterion

variable {G A : Type} [Group G] [Finite G] [Group A] [Finite A]
  {Z₀ : Subgroup G} [Z₀.Normal] {η₀ : OrdinaryIrreducibleCharacter Z₀}
  {Z : Subgroup A} [Z.Normal] {η : OrdinaryIrreducibleCharacter Z}

def originalQuotient (L : Subgroup G) : Subgroup (G ⧸ Z₀) :=
  L.map (QuotientGroup.mk' Z₀)

omit [Finite G] in
theorem originalPreimage_eq (L : Subgroup G) (hZL : Z₀ ≤ L) :
    preimage Z₀ (originalQuotient (Z₀ := Z₀) L) = L :=
  Subgroup.comap_map_eq_self (by simpa using hZL)

def originalPreimageEquiv (L : Subgroup G) (hZL : Z₀ ≤ L) :
    preimage Z₀ (originalQuotient (Z₀ := Z₀) L) ≃* L :=
  MulEquiv.subgroupCongr (originalPreimage_eq L hZL)

def originalCharacter (L : Subgroup G) (hZL : Z₀ ≤ L)
    (τ : OrdinaryIrreducibleCharacter L)
    (hτ : Irr.LiesAbove (Subgroup.inclusion hZL) (Irr.ofOrdinary η₀) (Irr.ofOrdinary τ)) :
    Characters Z₀ η₀ (originalQuotient (Z₀ := Z₀) L) :=
  ⟨Irr.ofOrdinary (τ.pullbackOfEquiv (originalPreimageEquiv L hZL)), hτ⟩

def originalTopEquiv : preimage Z₀ (⊤ : Subgroup (G ⧸ Z₀)) ≃* G where
  toFun g := g
  invFun g := ⟨g, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def originalTopCharacter (χ : OrdinaryIrreducibleCharacter G)
    (hχ : Irr.LiesAbove Z₀.subtype (Irr.ofOrdinary η₀) (Irr.ofOrdinary χ)) :
    Characters Z₀ η₀ ⊤ :=
  ⟨Irr.ofOrdinary (χ.pullbackOfEquiv (originalTopEquiv (Z₀ := Z₀))), hχ⟩

namespace Data

variable (D : Data Z₀ η₀ Z η)

def forwardSubgroup (L : Subgroup G) : Subgroup A :=
  preimage Z ((originalQuotient (Z₀ := Z₀) L).comap D.quotientEquiv.toMonoidHom)

theorem le_forwardSubgroup (L : Subgroup G) : Z ≤ D.forwardSubgroup L :=
  le_preimage _ _

def forwardCharacter (L : Subgroup G) (hZL : Z₀ ≤ L)
    (τ : OrdinaryIrreducibleCharacter L)
    (hτ : Irr.LiesAbove (Subgroup.inclusion hZL) (Irr.ofOrdinary η₀) (Irr.ofOrdinary τ)) :
    OrdinaryIrreducibleCharacter (D.forwardSubgroup L) :=
  (D.correspondence _ (originalCharacter L hZL τ hτ)).val.realization

theorem forwardCharacter_field (L : Subgroup G) (hZL : Z₀ ≤ L)
    (τ : OrdinaryIrreducibleCharacter L)
    (hτ : Irr.LiesAbove (Subgroup.inclusion hZL) (Irr.ofOrdinary η₀) (Irr.ofOrdinary τ)) :
    (D.forwardCharacter L hZL τ hτ).field = τ.field := by
  exact (Irr.realization_field _).trans
    ((D.preserves_field _ _).trans (τ.pullback_field _ _))

theorem forwardCharacter_above (L : Subgroup G) (hZL : Z₀ ≤ L)
    (τ : OrdinaryIrreducibleCharacter L)
    (hτ : Irr.LiesAbove (Subgroup.inclusion hZL) (Irr.ofOrdinary η₀) (Irr.ofOrdinary τ)) :
    Irr.LiesAbove (Subgroup.inclusion (D.le_forwardSubgroup L))
      (Irr.ofOrdinary η) (Irr.ofOrdinary (D.forwardCharacter L hZL τ hτ)) := by
  have h := (D.correspondence _ (originalCharacter L hZL τ hτ)).property
  change characterInnerProduct η.character _ ≠ 0 at h ⊢
  convert h using 1
  congr 1
  funext z
  exact congrFun (Irr.realization_character _) _

def replacementTopEquiv :
    preimage Z ((⊤ : Subgroup (G ⧸ Z₀)).comap D.quotientEquiv.toMonoidHom) ≃* A where
  toFun a := a
  invFun a := ⟨a, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def forwardAmbientCharacter (χ : OrdinaryIrreducibleCharacter G)
    (hχ : Irr.LiesAbove Z₀.subtype (Irr.ofOrdinary η₀) (Irr.ofOrdinary χ)) :
    OrdinaryIrreducibleCharacter A :=
  ((D.correspondence ⊤ (originalTopCharacter χ hχ)).val.realization).pullbackOfEquiv
    D.replacementTopEquiv.symm

theorem forwardAmbientCharacter_field (χ : OrdinaryIrreducibleCharacter G)
    (hχ : Irr.LiesAbove Z₀.subtype (Irr.ofOrdinary η₀) (Irr.ofOrdinary χ)) :
    (D.forwardAmbientCharacter χ hχ).field = χ.field := by
  exact (OrdinaryIrreducibleCharacter.pullback_field _
    D.replacementTopEquiv.symm.toMonoidHom D.replacementTopEquiv.symm.surjective).trans
    ((Irr.realization_field _).trans ((D.preserves_field _ _).trans (χ.pullback_field _ _)))

theorem forwardAmbientCharacter_above (χ : OrdinaryIrreducibleCharacter G)
    (hχ : Irr.LiesAbove Z₀.subtype (Irr.ofOrdinary η₀) (Irr.ofOrdinary χ)) :
    Irr.LiesAbove Z.subtype (Irr.ofOrdinary η)
      (Irr.ofOrdinary (D.forwardAmbientCharacter χ hχ)) := by
  have h := (D.correspondence ⊤ (originalTopCharacter χ hχ)).property
  change characterInnerProduct η.character _ ≠ 0 at h ⊢
  convert h using 1
  congr 1
  funext z
  change (D.correspondence ⊤ (originalTopCharacter χ hχ)).val.realization.character _ = _
  rw [Irr.realization_character]
  rfl

/-- The same original multiplicity is preserved on the literal intermediate subgroup. -/
theorem forward_homogeneous_restriction
    (L : Subgroup G) (hZL : Z₀ ≤ L)
    (χ : OrdinaryIrreducibleCharacter G)
    (hχ : Irr.LiesAbove Z₀.subtype (Irr.ofOrdinary η₀) (Irr.ofOrdinary χ))
    (τ : OrdinaryIrreducibleCharacter L)
    (hτ : Irr.LiesAbove (Subgroup.inclusion hZL) (Irr.ofOrdinary η₀) (Irr.ofOrdinary τ))
    (v : ℕ) (hres : ∀ l : L, χ.character (l : G) = (v : ℂ) * τ.character l) :
    ∀ l : D.forwardSubgroup L, (D.forwardAmbientCharacter χ hχ).character (l : A) =
      (v : ℂ) * (D.forwardCharacter L hZL τ hτ).character l := by
  have h := (D.homogeneous_restriction_iff (originalQuotient (Z₀ := Z₀) L) ⊤ le_top
    (originalCharacter L hZL τ hτ) (originalTopCharacter χ hχ) v).mp
      (fun x => (hres (originalPreimageEquiv L hZL x)).symm)
  intro l
  have hl := h l
  change (v : ℂ) * _ = _ at hl
  change (D.correspondence ⊤ (originalTopCharacter χ hχ)).val.realization.character _ =
    (v : ℂ) * (D.correspondence _ (originalCharacter L hZL τ hτ)).val.realization.character l
  simp only [Irr.realization_character]
  exact hl.symm

end Data
end Feit.LadischReplacement
