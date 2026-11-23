import Feit.LadischBKNTNormalizer

/-! The centralizer and invariance hypotheses of BKNT Theorem 4.3 are
identified with the actual replacement subgroup V and its literal action. -/

namespace Feit.LadischReplacement.Data

variable {G A : Type} [Group G] [Finite G] [Group A] [Finite A]
  {Z₀ : Subgroup G} [Z₀.Normal] {η₀ : OrdinaryIrreducibleCharacter Z₀}
  {Z : Subgroup A} [Z.Normal] {η : OrdinaryIrreducibleCharacter Z}
  (D : Data Z₀ η₀ Z η) (L : Subgroup A) [L.Normal]
  (hZL : Z ≤ L) (hcenter : Subgroup.center (L ⧸ Z.subgroupOf L) = ⊥)

attribute [local instance] normal_V

include hZL hcenter in
theorem bknt_centralizer_eq_V :
    Subgroup.centralizer (BKNT.ambientCenter (D.chiefGroup L) : Set A) = D.V := by
  rw [D.bknt_ambientCenter_eq L hZL hcenter, D.V_eq_centralizer]

include hZL hcenter in
/-- Invariance under V is precisely the invariance needed by the
published theorem, after identifying its actual center centralizer. -/
theorem bknt_invariant_of_V_invariant (τ : Irr (D.chiefGroup L))
    (hτ : ∀ v : D.V, ∀ k : D.chiefGroup L,
      τ (conjugationAction (D.chiefGroup L) (v : A) k) = τ k) :
    BKNT.CentralizerInvariant (D.chiefGroup L) τ := by
  intro g k
  have hg : (g : A) ∈ D.V := by
    rw [← D.bknt_centralizer_eq_V L hZL hcenter]
    exact g.property
  exact hτ ⟨g, hg⟩ k

include hZL hcenter in
theorem bknt_ordinaryInvariant_of_V_invariant (τ : OrdinaryIrreducibleCharacter (D.chiefGroup L))
    (hτ : ∀ v : D.V, ∀ k : D.chiefGroup L,
      τ.character (conjugationAction (D.chiefGroup L) (v : A) k) = τ.character k) :
    BKNT.CentralizerInvariant (D.chiefGroup L) (Irr.ofOrdinary τ) :=
  D.bknt_invariant_of_V_invariant L hZL hcenter (Irr.ofOrdinary τ) hτ

end Feit.LadischReplacement.Data
