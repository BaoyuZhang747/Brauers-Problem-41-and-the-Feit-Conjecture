import Feit.FaithfulCyclicCharacterExtensionR12
import Feit.FiniteCyclicInnerAction
import Feit.BrauerRealisation

/-! The literal original-group conclusion of red:q2-cyclic-centre.
The only published input is the existing cyclotomic Brauer realization.
Quasisimplicity is unnecessary for this construction beyond noncommutativity. -/
noncomputable section
namespace Feit.CyclicCentreInnerMatchedPairR12
open FiniteCyclicCarrier

variable {G : Type*} [Group G] [Finite G]

/-- The central cyclic carrier is proper in every nonabelian group. -/
theorem carrier_proper (x : G) (hnonabelian : ¬ IsMulCommutative G) :
    carrier (Subgroup.center G) x < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro he
  apply hnonabelian
  refine ⟨⟨fun a b => ?_⟩⟩
  obtain ⟨z, i, hi⟩ := exists_zpow (Subgroup.center G) x
    ⟨a, by rw [he]; trivial⟩
  obtain ⟨w, j, hj⟩ := exists_zpow (Subgroup.center G) x
    ⟨b, by rw [he]; trivial⟩
  change (z : G) * x ^ i = a at hi
  change (w : G) * x ^ j = b at hj
  rw [← hi, ← hj]
  have hwi : Commute (x ^ i) (w : G) :=
    Subgroup.mem_center_iff.mp w.property (x ^ i)
  have hzj : Commute (x ^ j) (z : G) :=
    Subgroup.mem_center_iff.mp z.property (x ^ j)
  calc
    _ = (z : G) * w * (x ^ i * x ^ j) := hwi.mul_mul_mul_comm _ _
    _ = (w : G) * z * (x ^ j * x ^ i) := by
      rw [(Subgroup.mem_center_iff.mp z.property w).symm,
        ← zpow_add, add_comm i j, zpow_add]
    _ = _ := (hzj.mul_mul_mul_comm _ _).symm

/-- Choose a primitive value compatible with the original central character. -/
theorem exists_compatible_primitive (ρ : OrdinaryIrreducibleCharacter G)
    (hfaithful : Function.Injective ρ.centralCharacter) (x : G) :
    ∃ c : ℂˣ, IsPrimitiveRoot (c : ℂ) (orderOf x) ∧
      ∀ j : ℕ, ∀ hj : x ^ j ∈ Subgroup.center G,
        c ^ j = ρ.centralCharacter ⟨x ^ j, hj⟩ := by
  let X := Subgroup.zpowers x
  letI : CommGroup X := IsCyclic.commGroup
  let D := (Subgroup.center G).subgroupOf X
  let f : D →* Subgroup.center G :=
    { toFun := fun d => ⟨d.val.val, d.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : Subgroup.center G => (z : G)) h
  obtain ⟨α, hα, hres⟩ := FaithfulCyclicCharacterExtensionR12.exists_faithful_extension
    D (ρ.centralCharacter.comp f) (hfaithful.comp hf)
  let g : X := ⟨x, Subgroup.mem_zpowers x⟩
  refine ⟨α g, ?_, ?_⟩
  · apply IsPrimitiveRoot.coe_units_iff.mpr
    apply IsPrimitiveRoot.iff_orderOf.mpr
    exact (orderOf_injective α hα g).trans
      (orderOf_injective X.subtype Subtype.val_injective g).symm
  · intro j hj
    have h := DFunLike.congr_fun hres (⟨g ^ j, hj⟩ : D)
    change α (g ^ j) = ρ.centralCharacter ⟨x ^ j, hj⟩ at h
    simpa only [map_pow] using h

variable [IsCyclic (Subgroup.center G)]

theorem compatible_valueField (ρ : OrdinaryIrreducibleCharacter G)
    (hfaithful : Function.Injective ρ.centralCharacter) (x : G) (c : ℂˣ)
    (hc : IsPrimitiveRoot (c : ℂ) (orderOf x)) :
    valueField (Subgroup.center G) ρ.centralCharacter c =
      cyclotomicField (Nat.lcm (orderOf x) (Nat.card (Subgroup.center G))) := by
  letI : CommGroup (Subgroup.center G) := IsCyclic.commGroup
  rw [valueField, FaithfulCyclicCharacterExtensionR12.faithful_field ρ.centralCharacter hfaithful,
    ← cyclotomicField_eq_adjoin_primitiveRoot (orderOf_pos x) hc,
    cyclotomicField_sup Nat.card_pos (orderOf_pos x), Nat.lcm_comm]

/-- The actual ambient group, lower subgroup, linear lower character and exact field
are all retained, with the prescribed inner action and original upper character. -/
theorem exists_realization (ρ : OrdinaryIrreducibleCharacter G)
    (hfaithful : Function.Injective ρ.centralCharacter) (hnonabelian : ¬ IsMulCommutative G)
    (x : G) (m : ℕ) (horder : orderOf x = m)
    (hfield : ρ.field ≤ cyclotomicField m) (hBrauer : BrauerRealisationInput G) :
    ∃ D : CyclotomicMatchedPairRealization G ρ (innerAutomorphisms G),
      D.ambient = G ∧ HEq D.lower (carrier (Subgroup.center G) x) ∧
      D.pair.lowerDimension = 1 ∧ D.pair.alpha.degree = 1 ∧
      D.pair.alpha.field = cyclotomicField (Nat.lcm m (Nat.card (Subgroup.center G))) := by
  obtain ⟨c, hc, hp⟩ := exists_compatible_primitive ρ hfaithful x
  have hv := compatible_valueField ρ hfaithful x c hc
  rw [horder] at hv
  have hle : ρ.field ≤ valueField (Subgroup.center G) ρ.centralCharacter c := by
    rw [hv]
    exact hfield.trans (cyclotomicField_le_of_dvd (Nat.dvd_lcm_left _ _))
  let D := FiniteCyclicInnerAction.realization ρ x c hp
    (hBrauer.realise ρ).representation (hBrauer.realise ρ).affords
    (carrier_proper x hnonabelian) hle
  refine ⟨D, rfl, HEq.rfl, rfl, rfl, ?_⟩
  exact (FiniteCyclicInnerAction.realization_alpha_field ρ x c hp
    (hBrauer.realise ρ).representation (hBrauer.realise ρ).affords
    (carrier_proper x hnonabelian) hle).trans hv

end Feit.CyclicCentreInnerMatchedPairR12
