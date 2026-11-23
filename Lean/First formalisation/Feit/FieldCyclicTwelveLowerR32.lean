import Feit.F4CoxeterCyclicLowerR30
import Feit.LangCarrierSourceR11
import Mathlib.Data.ZMod.QuotientGroup

/-! Ordinary-field lower geometry at the arbitrary positive period f.
The SAME Lang witness and SAME alpha determine the unique carrier line.
Only the faithful ordinary inner-plus-field action is supplied; properness,
intersection and the coefficient return are derived. -/
noncomputable section
namespace Feit.FieldCyclicTwelveLowerR32
open EndomorphismFixedPeriodR11
open scoped IsMulCommutative

section General

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < f)
  [Fintype (fixed sigma f)]
  (L0 : Subgroup X) [Finite L0] [IsCyclic L0]
  (hL0 : ∀ l : L0, sigma l.val = l.val) (n : L0) (a : X)
  (ha : a⁻¹ * sigma^[f] a = (n : X)⁻¹)

abbrev lower := LangCarrierGeometryR11.lower sigma f hr L0 hL0 n a ha
abbrev element := LangCarrierGeometryR11.element sigma f hr L0 hL0 n a ha
abbrev carrier := CyclicNormCarrier.carrier (lower sigma f hr L0 hL0 n a ha)
  (element sigma f hr L0 hL0 n a ha)
abbrev lowerEquiv := LangCarrierGeometryR11.lowerEquiv sigma f hr L0 hL0 n a ha

def beta (lambda : L0 →* ℂˣ) : lower sigma f hr L0 hL0 n a ha →* ℂˣ :=
  lambda.comp (lowerEquiv sigma f hr L0 hL0 n a ha).symm.toMonoidHom

theorem beta_field (lambda : L0 →* ℂˣ) (hb : Function.Injective lambda) :
    characterField (fun l => (beta sigma f hr L0 hL0 n a ha lambda l : ℂ)) =
      cyclotomicField (Nat.card L0) :=
  (characterField_comp_eq_of_surjective (fun l => (lambda l : ℂ))
    (lowerEquiv sigma f hr L0 hL0 n a ha).symm
    (lowerEquiv sigma f hr L0 hL0 n a ha).symm.surjective).trans
      (FaithfulCyclicCharacterExtensionR12.faithful_field lambda hb)

theorem beta_original (lambda : L0 →* ℂˣ) (l : L0) :
    beta sigma f hr L0 hL0 n a ha lambda (lowerEquiv sigma f hr L0 hL0 n a ha l) =
      lambda l := by
  change lambda ((lowerEquiv sigma f hr L0 hL0 n a ha).symm
    (lowerEquiv sigma f hr L0 hL0 n a ha l)) = _
  rw [MulEquiv.symm_apply_apply]

variable (horder : orderOf (automorphism sigma f hr) = f)
  (hfaith : Function.Injective (CyclicLiftSourceTransportR14.action (automorphism sigma f hr)))

include hfaith in
theorem centralizer_eq_bot :
    Subgroup.centralizer (LangCarrierGeometryR11.normal sigma f hr :
      Set (LangCarrierGeometryR11.Ambient sigma f hr)) = ⊥ := by
  rw [← conjugationAction_ker, MonoidHom.ker_eq_bot_iff]
  intro x y h
  apply hfaith
  exact congrArg (MulAut.congr (CyclicAutomorphismAmbient.normalEquiv
    (automorphism sigma f hr)).symm) h

include horder hfaith in
theorem lower_lt_normal (hcard : Nat.card L0 ≠ 1) :
    lower sigma f hr L0 hL0 n a ha < LangCarrierGeometryR11.normal sigma f hr := by
  refine lt_iff_le_and_ne.mpr ⟨LangCarrierGeometryR11.lower_le_normal
    sigma f hr L0 hL0 n a ha, ?_⟩
  intro he
  let e := lowerEquiv sigma f hr L0 hL0 n a ha
  have hall (l : L0) : l = 1 := by
    have hc : (e l : LangCarrierGeometryR11.Ambient sigma f hr) ∈
        Subgroup.centralizer (LangCarrierGeometryR11.normal sigma f hr :
          Set (LangCarrierGeometryR11.Ambient sigma f hr)) := by
      apply Subgroup.mem_centralizer_iff.mpr
      intro x hx
      have hxM : x ∈ lower sigma f hr L0 hL0 n a ha := by rw [he]; exact hx
      let m := e.symm ⟨x, hxM⟩
      have hm : (e m : LangCarrierGeometryR11.Ambient sigma f hr) = x :=
        congrArg Subtype.val (e.apply_symm_apply ⟨x, hxM⟩)
      rw [← hm]
      have hh := congrArg (fun t : L0 =>
        (e t : LangCarrierGeometryR11.Ambient sigma f hr))
        (isMulCommutative_iff.mp inferInstance m l)
      simpa only [map_mul, Subgroup.coe_mul] using hh
    rw [centralizer_eq_bot sigma f hr hfaith] at hc
    have hv := Subgroup.mem_bot.mp hc
    apply e.injective
    apply Subtype.ext
    simpa only [map_one, Subgroup.coe_one] using hv
  exact hcard (Nat.card_eq_one_iff_exists.mpr ⟨1, hall⟩)

include horder in
theorem intersection :
    LangCarrierGeometryR11.normal sigma f hr ⊓ carrier sigma f hr L0 hL0 n a ha =
      lower sigma f hr L0 hL0 n a ha := by
  rw [inf_comm]
  exact LangCarrierGeometryR11.carrier_intersection sigma f hr L0 hL0 n a ha horder

theorem cover :
    LangCarrierGeometryR11.normal sigma f hr ⊔ carrier sigma f hr L0 hL0 n a ha = ⊤ := by
  apply CyclicNormCarrier.ambient_cover
  have hq : QuotientGroup.mk' (LangCarrierGeometryR11.normal sigma f hr)
      (element sigma f hr L0 hL0 n a ha) = CyclicAutomorphismAmbient.generator
        (automorphism sigma f hr) :=
    (CyclicAutomorphismAmbient.quotientEquiv (automorphism sigma f hr)).injective rfl
  rw [hq]
  apply top_unique
  intro x _
  exact CyclicAutomorphismAmbient.generator_spans _ x

def geometry (hcard : Nat.card L0 ≠ 1) :
    MatchedPairGeometry (LangCarrierGeometryR11.normal sigma f hr)
      (carrier sigma f hr L0 hL0 n a ha) where
  normal := inferInstance
  centralizer_le := by
    rw [centralizer_eq_bot sigma f hr hfaith]
    exact bot_le
  factor := CentralInflationSourceR11.factor_of_sup_top _ _ (cover sigma f hr L0 hL0 n a ha)
  lower_proper := by
    rw [intersection sigma f hr L0 hL0 n a ha horder]
    exact lower_lt_normal sigma f hr L0 hL0 n a ha horder hfaith hcard

def intersectionEquiv :
    (LangCarrierGeometryR11.normal sigma f hr ⊓ carrier sigma f hr L0 hL0 n a ha :
      Subgroup (LangCarrierGeometryR11.Ambient sigma f hr)) ≃*
        lower sigma f hr L0 hL0 n a ha :=
  MulEquiv.subgroupCongr (intersection sigma f hr L0 hL0 n a ha horder)

def lowerCharacter (lambda : L0 →* ℂˣ) : OrdinaryIrreducibleCharacter
    (LangCarrierGeometryR11.normal sigma f hr ⊓ carrier sigma f hr L0 hL0 n a ha :
      Subgroup (LangCarrierGeometryR11.Ambient sigma f hr)) :=
  OrdinaryIrreducibleCharacter.ofLinearCharacter
    ((beta sigma f hr L0 hL0 n a ha lambda).comp
      (intersectionEquiv sigma f hr L0 hL0 n a ha horder).toMonoidHom)

theorem lowerCharacter_field (lambda : L0 →* ℂˣ) (hb : Function.Injective lambda) :
    (lowerCharacter sigma f hr L0 hL0 n a ha horder lambda).field =
      cyclotomicField (Nat.card L0) := by
  change characterField (lowerCharacter sigma f hr L0 hL0 n a ha horder lambda).character = _
  have he : (lowerCharacter sigma f hr L0 hL0 n a ha horder lambda).character =
      (fun m => (beta sigma f hr L0 hL0 n a ha lambda m : ℂ)) ∘
        intersectionEquiv sigma f hr L0 hL0 n a ha horder := by
    funext m
    exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ m
  rw [he, characterField_comp_eq_of_surjective _ _
    (intersectionEquiv sigma f hr L0 hL0 n a ha horder).surjective]
  exact beta_field sigma f hr L0 hL0 n a ha lambda hb

theorem lower_trace (lambda : L0 →* ℂˣ) (Y : carrier sigma f hr L0 hL0 n a ha →* ℂˣ)
    (hY : ∀ l : L0, Y (Subgroup.inclusion (CyclicNormCarrier.le_carrier
      (lower sigma f hr L0 hL0 n a ha) (element sigma f hr L0 hL0 n a ha))
        (lowerEquiv sigma f hr L0 hL0 n a ha l)) = lambda l)
    (m : (LangCarrierGeometryR11.normal sigma f hr ⊓ carrier sigma f hr L0 hL0 n a ha :
      Subgroup (LangCarrierGeometryR11.Ambient sigma f hr))) :
    (Y ⟨(m : LangCarrierGeometryR11.Ambient sigma f hr), m.property.2⟩ : ℂ) =
      (lowerCharacter sigma f hr L0 hL0 n a ha horder lambda).character m := by
  let e := lowerEquiv sigma f hr L0 hL0 n a ha
  let l := e.symm (intersectionEquiv sigma f hr L0 hL0 n a ha horder m)
  have hl : e l = intersectionEquiv sigma f hr L0 hL0 n a ha horder m := e.apply_symm_apply _
  have he : Subgroup.inclusion (CyclicNormCarrier.le_carrier
      (lower sigma f hr L0 hL0 n a ha) (element sigma f hr L0 hL0 n a ha)) (e l) =
      (⟨(m : LangCarrierGeometryR11.Ambient sigma f hr), m.property.2⟩ :
        carrier sigma f hr L0 hL0 n a ha) := by
    apply Subtype.ext
    exact congrArg (fun x : lower sigma f hr L0 hL0 n a ha =>
      (x : LangCarrierGeometryR11.Ambient sigma f hr)) hl
  have hv := congrArg (fun z : ℂˣ => (z : ℂ)) (hY l)
  rw [he] at hv
  rw [lowerCharacter, OrdinaryIrreducibleCharacter.ofLinearCharacter_character]
  exact hv

include horder in
theorem same_line_return (lambda : L0 →* ℂˣ) (hb : Function.Injective lambda)
    (Y : carrier sigma f hr L0 hL0 n a ha →* ℂˣ)
    (hY : ∀ l : L0, Y (Subgroup.inclusion (CyclicNormCarrier.le_carrier
      (lower sigma f hr L0 hL0 n a ha) (element sigma f hr L0 hL0 n a ha))
        (lowerEquiv sigma f hr L0 hL0 n a ha l)) = lambda l)
    (alpha : cyclotomicClosureˣ)
    (hYalpha : (Y (CyclicNormCarrier.generator (lower sigma f hr L0 hL0 n a ha)
      (element sigma f hr L0 hL0 n a ha)) : ℂ) = (alpha : cyclotomicClosure))
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfixK : ∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField (Nat.card L0) → tau z = z)
    (ell : LangCarrierGeometryR11.Ambient sigma f hr ⧸
      LangCarrierGeometryR11.normal sigma f hr →* ℂˣ)
    (hell : (ell (CyclicAutomorphismAmbient.generator (automorphism sigma f hr)) : ℂ) =
      ((tau (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ)) :
    LinearCharacterGalois.coefficient tau Y =
      (ell.comp ((QuotientGroup.mk' (LangCarrierGeometryR11.normal sigma f hr)).comp
        (carrier sigma f hr L0 hL0 n a ha).subtype)) * Y := by
  let M := lower sigma f hr L0 hL0 n a ha
  let h := element sigma f hr L0 hL0 n a ha
  let N := LangCarrierGeometryR11.normal sigma f hr
  have hp : h ^ CyclicNormCarrier.period N h ∈ M := by
    rw [LangCarrierGeometryR11.element_period sigma f hr L0 hL0 n a ha horder]
    rw [LangCarrierGeometryR11.element_power]
    exact (lowerEquiv sigma f hr L0 hL0 n a ha n).property
  have hroot : LinearCharacterGalois.closure Y (CyclicNormCarrier.generator M h) = alpha := by
    apply Units.ext
    apply Subtype.ext
    exact (LinearCharacterGalois.closure_coe Y (CyclicNormCarrier.generator M h)).trans hYalpha
  apply G2OriginalOddLangReturnR28.prescribed_line_return N M h
    (LangCarrierGeometryR11.lower_le_normal sigma f hr L0 hL0 n a ha)
    (LangCarrierGeometryR11.element_centralizes sigma f hr L0 hL0 n a ha) hp
    (beta sigma f hr L0 hL0 n a ha lambda) Y
  · intro m
    obtain ⟨l, rfl⟩ := (lowerEquiv sigma f hr L0 hL0 n a ha).surjective m
    rw [hY, beta_original]
  · apply MonoidHom.ext
    intro m
    apply Units.ext
    rw [LinearCharacterGalois.coefficient_coe]
    have hm : (((LinearCharacterGalois.closure (beta sigma f hr L0 hL0 n a ha lambda) m :
        cyclotomicClosureˣ) : cyclotomicClosure) : ℂ) ∈ cyclotomicField (Nat.card L0) := by
      rw [LinearCharacterGalois.closure_coe, ← beta_field sigma f hr L0 hL0 n a ha lambda hb]
      exact mem_characterField _ m
    rw [hfixK _ hm, LinearCharacterGalois.closure_coe]
  · have hq : QuotientGroup.mk' N h =
        CyclicAutomorphismAmbient.generator (automorphism sigma f hr) :=
      (CyclicAutomorphismAmbient.quotientEquiv (automorphism sigma f hr)).injective rfl
    apply Units.ext
    change (ell (QuotientGroup.mk' N h) : ℂ) =
      ((CyclotomicKummerCocycle.ratio (LinearCharacterGalois.closure Y
        (CyclicNormCarrier.generator M h)) tau : cyclotomicClosure) : ℂ)
    rw [hq, hroot, CyclotomicKummerCocycle.ratio_val]
    exact hell


end General

section PrimeCycle
variable {X : Type*} [Group X] (sigma : X →* X)

abbrev primeCycle (z : fixed sigma 1) : Subgroup X := Subgroup.zpowers (z : X)

theorem primeCycle_fixed (z : fixed sigma 1) (l : primeCycle sigma z) :
    sigma l.val = l.val := by
  have hz : (z : X) ∈ fixed sigma 1 := z.property
  have hl := (Subgroup.zpowers_le.mpr hz) l.property
  simpa only [mem_fixed, Function.iterate_one] using hl

theorem primeCycle_card (z : fixed sigma 1) (hz : orderOf z = 12) :
    Nat.card (primeCycle sigma z) = 12 := by
  rw [primeCycle, Nat.card_zpowers, Subgroup.orderOf_coe, hz]

/-- The faithful C12 line and the required element are constructed before the
Lang witness. The same alpha is used in the unique carrier extension, even f=1. -/
theorem exists_same_alpha (f : ℕ) (hf : 0 < f)
    [Finite (fixed sigma f)]
    (horder : orderOf (automorphism sigma f hf) = f)
    (hLang : ∀ n : X, ∃ a : X, a⁻¹ * sigma^[f] a = n⁻¹)
    (z : fixed sigma 1) (hz : orderOf z = 12)
    (xi : ℂ) (hxi : xi ^ 12 = 1)
    (alpha : cyclotomicClosureˣ) (halpha : ((alpha : cyclotomicClosure) : ℂ) ^ f = xi) :
    ∃ lambda : primeCycle sigma z →* ℂˣ, Function.Injective lambda ∧
      characterField (fun l => (lambda l : ℂ)) = cyclotomicField 12 ∧
      ∃ n : primeCycle sigma z, (lambda n : ℂ) = xi ∧
      ∃ a : X, ∃ ha : a⁻¹ * sigma^[f] a = (n : X)⁻¹,
      CyclicNormCarrier.carrier
          (LangCarrierGeometryR11.lower sigma f hf (primeCycle sigma z)
            (primeCycle_fixed sigma z) n a ha)
          (LangCarrierGeometryR11.element sigma f hf (primeCycle sigma z)
            (primeCycle_fixed sigma z) n a ha) ⊓
        LangCarrierGeometryR11.normal sigma f hf =
          LangCarrierGeometryR11.lower sigma f hf (primeCycle sigma z)
            (primeCycle_fixed sigma z) n a ha ∧
      ∃! Y : CyclicNormCarrier.carrier
          (LangCarrierGeometryR11.lower sigma f hf (primeCycle sigma z)
            (primeCycle_fixed sigma z) n a ha)
          (LangCarrierGeometryR11.element sigma f hf (primeCycle sigma z)
            (primeCycle_fixed sigma z) n a ha) →* ℂˣ,
        (∀ l : primeCycle sigma z, Y (Subgroup.inclusion
          (CyclicNormCarrier.le_carrier _ _)
          (LangCarrierGeometryR11.lowerEquiv sigma f hf (primeCycle sigma z)
            (primeCycle_fixed sigma z) n a ha l)) = lambda l) ∧
        (Y (CyclicNormCarrier.generator _ _) : ℂ) = ((alpha : cyclotomicClosure) : ℂ) := by
  have hcard : Nat.card (primeCycle sigma z) = 12 := primeCycle_card sigma z hz
  letI : Finite (primeCycle sigma z) := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  obtain ⟨lambda, hinj, hfield, n, hn⟩ :=
    F4CoxeterCyclicLowerR30.exists_faithful_value
      (G := primeCycle sigma z) xi (by simpa only [hcard] using hxi) 1
  have hn' : (lambda n : ℂ) = xi := by simpa only [pow_one] using hn
  obtain ⟨a, ha⟩ := hLang (n : X)
  refine ⟨lambda, hinj, hcard ▸ hfield, n, hn', a, ha, ?_⟩
  exact LangCarrierSourceR11.source_carrier sigma f hf (primeCycle sigma z)
    (primeCycle_fixed sigma z) n a ha horder lambda ((alpha : cyclotomicClosure) : ℂ)
    (halpha.trans hn'.symm)

end PrimeCycle
end Feit.FieldCyclicTwelveLowerR32
