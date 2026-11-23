import Feit.SmallUnitaryPrescribedScalarCompatibilityR27

/-! Properness of the literal lower normal intersection.
The central cyclic properness theorem is reused inside the same normal group.
Original cover, character-row and action-image identifications remain separate. -/

noncomputable section
namespace Feit.SmallUnitaryNativeCarrierPropernessR27

variable {E : Type*} [Group E] [Finite E] (T : Subgroup E) [T.Normal]
  (hZT : Subgroup.centralizer (T : Set E) ≤ T)
  (ρ : OrdinaryIrreducibleCharacter T)

theorem lower_carrier_proper_of_degree_gt_one
    (hindex : Nat.card (E ⧸ T) = 2) (hdegree : 1 < ρ.degree) (h : E) :
    FiniteCyclicCarrier.carrier (Subgroup.centralizer (T : Set E)) (h ^ 2) < T := by
  have hnonabelian : ¬ IsMulCommutative T := by
    intro hcomm
    letI : IsMulCommutative T := hcomm
    exact (Nat.ne_of_gt hdegree) (ρ.degree_eq_one_of_isMulCommutative)
  have hx : h ^ 2 ∈ T := by
    apply (QuotientGroup.eq_one_iff (h ^ 2)).mp
    change QuotientGroup.mk' T (h ^ 2) = 1
    rw [map_pow]
    simpa only [hindex] using (pow_card_eq_one' (x := QuotientGroup.mk' T h))
  let x : T := ⟨h ^ 2, hx⟩
  have hcenter : (Subgroup.center T).map T.subtype =
      Subgroup.centralizer (T : Set E) := by
    apply le_antisymm
    · rintro y ⟨z, hz, rfl⟩ t ht
      exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨t, ht⟩)
    · intro y hy
      let z := FiniteCyclicCentralCharacter.centerMap T hZT ⟨y, hy⟩
      exact ⟨z.val, z.property, rfl⟩
  have hmap : (FiniteCyclicCarrier.carrier (Subgroup.center T) x).map T.subtype <
      (⊤ : Subgroup T).map T.subtype :=
    (Subgroup.map_lt_map_iff_of_injective T.subtype_injective).mpr
      (CyclicCentreInnerMatchedPairR12.carrier_proper x hnonabelian)
  change ((Subgroup.center T) ⊔ Subgroup.zpowers x).map T.subtype <
    (⊤ : Subgroup T).map T.subtype at hmap
  rw [Subgroup.map_sup, hcenter, MonoidHom.map_zpowers,
    ← MonoidHom.range_eq_map, T.range_subtype] at hmap
  exact hmap

end Feit.SmallUnitaryNativeCarrierPropernessR27
