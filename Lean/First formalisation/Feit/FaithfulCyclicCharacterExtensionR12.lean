import Feit.CyclicComplexPairingR3
import Feit.CyclicCarrierValueField
import Mathlib.Data.ZMod.Units

/-! Faithful extension on the actual finite cyclic subgroup, and the exact
field of its values. This is the arithmetic step in red:q2-cyclic-centre. -/
noncomputable section
namespace Feit.FaithfulCyclicCharacterExtensionR12

theorem coprime_lift {d m : ℕ} [NeZero m] (hd : d ∣ m)
    (j : ℕ) (hj : j.Coprime d) :
    ∃ a : ℕ, a.Coprime m ∧ Nat.ModEq d a j := by
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hd (ZMod.unitOfCoprime j hj)
  refine ⟨(u : ZMod m).val, ZMod.val_coe_unit_coprime u, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have h := congrArg (fun v : (ZMod d)ˣ => (v : ZMod d)) hu
  simpa only [ZMod.unitsMap_val, ZMod.cast_eq_val, ZMod.coe_unitOfCoprime] using h

variable {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]

/-- A faithful line on any subgroup extends faithfully to the SAME cyclic group. -/
theorem exists_faithful_extension (H : Subgroup G) (α : H →* ℂˣ)
    (hα : Function.Injective α) :
    ∃ β : G →* ℂˣ, Function.Injective β ∧ β.comp H.subtype = α := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  let β := CyclicComplexPairingR3.primitiveCharacter g hg
  have hβ : Function.Injective β :=
    CyclicComplexPairingR3.primitiveCharacter_injective g hg
  obtain ⟨h, hh⟩ := IsCyclic.exists_generator (α := H)
  letI : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  letI : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  have hp : IsPrimitiveRoot (β h) (Nat.card H) :=
    IsPrimitiveRoot.iff_orderOf.mpr
      ((orderOf_injective (β.comp H.subtype) (hβ.comp Subtype.val_injective) h).trans
        (orderOf_eq_card_of_forall_mem_zpowers hh))
  have hq : IsPrimitiveRoot (α h) (Nat.card H) :=
    IsPrimitiveRoot.iff_orderOf.mpr
      ((orderOf_injective α hα h).trans (orderOf_eq_card_of_forall_mem_zpowers hh))
  obtain ⟨j, _, hj, he⟩ := hp.isPrimitiveRoot_iff'.mp hq
  obtain ⟨a, ha, haj⟩ := coprime_lift H.card_subgroup_dvd_card j hj
  let γ : G →* ℂˣ := β.comp (powMonoidHom a)
  refine ⟨γ, hβ.comp ha.symm.pow_left_bijective.injective, ?_⟩
  apply (MonoidHom.eq_iff_eq_on_generator hh _ _).mpr
  change β ((h : G) ^ a) = α h
  rw [map_pow]
  apply Eq.trans _ he
  apply (hp.isOfFinOrder (NeZero.ne (Nat.card H))).pow_eq_pow_iff_modEq.mpr
  simpa only [← hp.eq_orderOf] using haj

/-- The field of a faithful cyclic character is the literal full cyclotomic field. -/
theorem faithful_field (α : G →* ℂˣ) (hα : Function.Injective α) :
    characterField (fun g => (α g : ℂ)) = cyclotomicField (Nat.card G) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hp : IsPrimitiveRoot (α g : ℂ) (Nat.card G) :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr
      ((orderOf_injective α hα g).trans (orderOf_eq_card_of_forall_mem_zpowers hg)))
  have he : CyclicCarrierValueField.cyclicLine g hg (α g) hp
      (orderOf_eq_card_of_forall_mem_zpowers hg) = α :=
    (MonoidHom.eq_iff_eq_on_generator hg _ _).mpr
      (CyclicCarrierValueField.cyclicLine_generator g hg (α g) hp _)
  rw [← he]
  exact CyclicCarrierValueField.cyclicLine_field g hg Nat.card_pos (α g) hp _

end Feit.FaithfulCyclicCharacterExtensionR12
