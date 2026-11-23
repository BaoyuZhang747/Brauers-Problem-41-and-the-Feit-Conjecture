import Feit.SelectorStabilizerGeometryR2

/-! The literal subgroup-character stabilizer in an ambient automorphism
group. Membership is transported through an actual subgroup equivalence
and a commuting action diagram. No abstract pair-preservation relation is
introduced. -/

noncomputable section
namespace Feit.EmbeddedPairAutomorphismsR3

variable {G U : Type} [Group G] [Group U] (H : Subgroup G) (η : Irr H)

def pairStabilizer : Subgroup (MulAut G) :=
  (SelectorStabilizerGeometryR2.preservingCharacter H η).map
    (BKNT.subgroupAutomorphisms H).subtype

theorem mem_pairStabilizer_iff (α : MulAut G) : α ∈ pairStabilizer H η ↔
    ∃ h : ∀ x : G, α x ∈ H ↔ x ∈ H,
      ∀ x : H, η (BKNT.restrictedAutomorphism H ⟨α, h⟩ x) = η x := by
  constructor
  · rintro ⟨a, ha, he⟩
    have he' : a.val = α := he
    subst α
    exact ⟨a.property, (Irr.automorphism_eq_self_iff _ η).mp ha⟩
  · rintro ⟨h, hη⟩
    exact ⟨⟨α, h⟩, (Irr.automorphism_eq_self_iff _ η).mpr hη, rfl⟩

theorem mem_of_equiv (e : U ≃* H) (χ : Irr U)
    (hχ : ∀ u, η (e u) = χ u) (α : MulAut G) (β : MulAut U)
    (hcompat : ∀ u, (e (β u) : G) = α (e u)) (hfixed : ∀ u, χ (β u) = χ u) :
    α ∈ pairStabilizer H η := by
  have hH : ∀ x : G, α x ∈ H ↔ x ∈ H := by
    intro x
    constructor
    · intro hx
      obtain ⟨v, hv⟩ := e.surjective ⟨α x, hx⟩
      have hv' : (e v : G) = α x := congrArg Subtype.val hv
      have hw : α (e (β.symm v)) = α x := by
        rw [← hcompat, β.apply_symm_apply, hv']
      exact (α.injective hw) ▸ (e (β.symm v)).property
    · intro hx
      obtain ⟨v, hv⟩ := e.surjective ⟨x, hx⟩
      have hv' : (e v : G) = x := congrArg Subtype.val hv
      rw [← hv', ← hcompat]
      exact (e (β v)).property
  apply (mem_pairStabilizer_iff H η α).mpr
  refine ⟨hH, ?_⟩
  intro x
  obtain ⟨u, rfl⟩ := e.surjective x
  have he : BKNT.restrictedAutomorphism H ⟨α, hH⟩ (e u) = e (β u) :=
    Subtype.ext (hcompat u).symm
  rw [he, hχ, hχ, hfixed]

/-- Normality of the actual inner subgroup gives literal inner times
pair factorization; this is the product used by the existing selector. -/
theorem innerProduct_of_le_sup (I : Subgroup (MulAut G))
    (hI : I ≤ innerAutomorphisms G ⊔ pairStabilizer H η) :
    SelectorAutomorphismGeometryR2.InnerProduct I (pairStabilizer H η) := by
  intro a
  obtain ⟨c, hc, b, hb, he⟩ := Subgroup.mem_sup_of_normal_left.mp (hI a.property)
  obtain ⟨g, rfl⟩ := hc
  exact ⟨g, ⟨b, hb⟩, he.symm⟩

end Feit.EmbeddedPairAutomorphismsR3
