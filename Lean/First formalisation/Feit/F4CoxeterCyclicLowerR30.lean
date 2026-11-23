import Feit.F4OriginalLowerGeometryR30
import Feit.G2OriginalCoxeterLowerReturnR29

/-! The prescribed Coxeter lower line on the actual cyclic subgroup.
The faithful line, required element, Lang carrier, properness and return
are deductions. The original fixed-subgroup/Lang application is separate. -/
noncomputable section
namespace Feit.F4CoxeterCyclicLowerR30
open EndomorphismFixedPeriodR11
open scoped IsMulCommutative

theorem exists_faithful_value {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]
    (xi : ℂ) (hxi : xi ^ Nat.card G = 1) (k : ℕ) :
    ∃ lambda : G →* ℂˣ, Function.Injective lambda ∧
      characterField (fun g => (lambda g : ℂ)) = cyclotomicField (Nat.card G) ∧
      ∃ n : G, (lambda n : ℂ) = xi ^ k := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  let lambda := CyclicComplexPairingR3.primitiveCharacter g hg
  have hb := CyclicComplexPairingR3.primitiveCharacter_injective g hg
  letI : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  have hp : IsPrimitiveRoot (lambda g : ℂ) (Nat.card G) :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr
      ((orderOf_injective lambda hb g).trans (orderOf_eq_card_of_forall_mem_zpowers hg)))
  obtain ⟨j, _, hj⟩ := hp.eq_pow_of_pow_eq_one hxi
  refine ⟨lambda, hb, FaithfulCyclicCharacterExtensionR12.faithful_field lambda hb,
    (g ^ j) ^ k, ?_⟩
  simpa only [map_pow, Units.val_pow_eq_pow_val, hj]

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]
  (L0 : Subgroup X) [Finite L0] [IsCyclic L0]
  (hL0 : ∀ l : L0, sigma l.val = l.val) (n : L0) (a : X)
  (ha : a⁻¹ * sigma^[2 * f] a = (n : X)⁻¹)

abbrev lower := LangCarrierGeometryR11.lower sigma (2 * f) hr L0 hL0 n a ha
abbrev element := LangCarrierGeometryR11.element sigma (2 * f) hr L0 hL0 n a ha
abbrev carrier := CyclicNormCarrier.carrier (lower sigma f hr L0 hL0 n a ha)
  (element sigma f hr L0 hL0 n a ha)
abbrev lowerEquiv := LangCarrierGeometryR11.lowerEquiv sigma (2 * f) hr L0 hL0 n a ha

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

variable (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition sigma f hr)

include A in
theorem lower_lt_normal (hcard : Nat.card L0 ≠ 1) :
    lower sigma f hr L0 hL0 n a ha < LangCarrierGeometryR11.normal sigma (2 * f) hr := by
  refine lt_iff_le_and_ne.mpr ⟨LangCarrierGeometryR11.lower_le_normal
    sigma (2 * f) hr L0 hL0 n a ha, ?_⟩
  intro he
  let e := lowerEquiv sigma f hr L0 hL0 n a ha
  have hall (l : L0) : l = 1 := by
    have hc : (e l : LangCarrierGeometryR11.Ambient sigma (2 * f) hr) ∈
        Subgroup.centralizer (LangCarrierGeometryR11.normal sigma (2 * f) hr :
          Set (LangCarrierGeometryR11.Ambient sigma (2 * f) hr)) := by
      apply Subgroup.mem_centralizer_iff.mpr
      intro x hx
      have hxM : x ∈ lower sigma f hr L0 hL0 n a ha := by rw [he]; exact hx
      let m := e.symm ⟨x, hxM⟩
      have hm : (e m : LangCarrierGeometryR11.Ambient sigma (2 * f) hr) = x :=
        congrArg Subtype.val (e.apply_symm_apply ⟨x, hxM⟩)
      rw [← hm]
      have hh := congrArg (fun t : L0 =>
        (e t : LangCarrierGeometryR11.Ambient sigma (2 * f) hr))
        (isMulCommutative_iff.mp inferInstance m l)
      simpa only [map_mul, Subgroup.coe_mul] using hh
    rw [G2OriginalFaithfulAmbientR28.centralizer_eq_bot sigma f hr A] at hc
    have hv := Subgroup.mem_bot.mp hc
    apply e.injective
    apply Subtype.ext
    simpa only [map_one, Subgroup.coe_one] using hv
  exact hcard (Nat.card_eq_one_iff_exists.mpr ⟨1, hall⟩)

include A in
theorem intersection :
    LangCarrierGeometryR11.normal sigma (2 * f) hr ⊓ carrier sigma f hr L0 hL0 n a ha =
      lower sigma f hr L0 hL0 n a ha := by
  rw [inf_comm]
  exact LangCarrierGeometryR11.carrier_intersection sigma (2 * f) hr L0 hL0 n a ha A.order

theorem cover :
    LangCarrierGeometryR11.normal sigma (2 * f) hr ⊔ carrier sigma f hr L0 hL0 n a ha = ⊤ := by
  apply CyclicNormCarrier.ambient_cover
  have hq : QuotientGroup.mk' (LangCarrierGeometryR11.normal sigma (2 * f) hr)
      (element sigma f hr L0 hL0 n a ha) = CyclicAutomorphismAmbient.generator
        (automorphism sigma (2 * f) hr) :=
    (CyclicAutomorphismAmbient.quotientEquiv (automorphism sigma (2 * f) hr)).injective rfl
  rw [hq]
  apply top_unique
  intro x _
  exact CyclicAutomorphismAmbient.generator_spans _ x

def geometry (hcard : Nat.card L0 ≠ 1) :
    MatchedPairGeometry (LangCarrierGeometryR11.normal sigma (2 * f) hr)
      (carrier sigma f hr L0 hL0 n a ha) where
  normal := inferInstance
  centralizer_le := by
    rw [G2OriginalFaithfulAmbientR28.centralizer_eq_bot sigma f hr A]
    exact bot_le
  factor := CentralInflationSourceR11.factor_of_sup_top _ _ (cover sigma f hr L0 hL0 n a ha)
  lower_proper := by
    rw [intersection sigma f hr L0 hL0 n a ha A]
    exact lower_lt_normal sigma f hr L0 hL0 n a ha A hcard

def intersectionEquiv :
    (LangCarrierGeometryR11.normal sigma (2 * f) hr ⊓ carrier sigma f hr L0 hL0 n a ha :
      Subgroup (LangCarrierGeometryR11.Ambient sigma (2 * f) hr)) ≃*
        lower sigma f hr L0 hL0 n a ha :=
  MulEquiv.subgroupCongr (intersection sigma f hr L0 hL0 n a ha A)

def lowerCharacter (lambda : L0 →* ℂˣ) : OrdinaryIrreducibleCharacter
    (LangCarrierGeometryR11.normal sigma (2 * f) hr ⊓ carrier sigma f hr L0 hL0 n a ha :
      Subgroup (LangCarrierGeometryR11.Ambient sigma (2 * f) hr)) :=
  OrdinaryIrreducibleCharacter.ofLinearCharacter
    ((beta sigma f hr L0 hL0 n a ha lambda).comp
      (intersectionEquiv sigma f hr L0 hL0 n a ha A).toMonoidHom)

theorem lowerCharacter_field (lambda : L0 →* ℂˣ) (hb : Function.Injective lambda) :
    (lowerCharacter sigma f hr L0 hL0 n a ha A lambda).field =
      cyclotomicField (Nat.card L0) := by
  change characterField (lowerCharacter sigma f hr L0 hL0 n a ha A lambda).character = _
  have he : (lowerCharacter sigma f hr L0 hL0 n a ha A lambda).character =
      (fun m => (beta sigma f hr L0 hL0 n a ha lambda m : ℂ)) ∘
        intersectionEquiv sigma f hr L0 hL0 n a ha A := by
    funext m
    exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ m
  rw [he, characterField_comp_eq_of_surjective _ _
    (intersectionEquiv sigma f hr L0 hL0 n a ha A).surjective]
  exact beta_field sigma f hr L0 hL0 n a ha lambda hb

theorem lower_trace (lambda : L0 →* ℂˣ) (Y : carrier sigma f hr L0 hL0 n a ha →* ℂˣ)
    (hY : ∀ l : L0, Y (Subgroup.inclusion (CyclicNormCarrier.le_carrier
      (lower sigma f hr L0 hL0 n a ha) (element sigma f hr L0 hL0 n a ha))
        (lowerEquiv sigma f hr L0 hL0 n a ha l)) = lambda l)
    (m : (LangCarrierGeometryR11.normal sigma (2 * f) hr ⊓ carrier sigma f hr L0 hL0 n a ha :
      Subgroup (LangCarrierGeometryR11.Ambient sigma (2 * f) hr))) :
    (Y ⟨(m : LangCarrierGeometryR11.Ambient sigma (2 * f) hr), m.property.2⟩ : ℂ) =
      (lowerCharacter sigma f hr L0 hL0 n a ha A lambda).character m := by
  let e := lowerEquiv sigma f hr L0 hL0 n a ha
  let l := e.symm (intersectionEquiv sigma f hr L0 hL0 n a ha A m)
  have hl : e l = intersectionEquiv sigma f hr L0 hL0 n a ha A m := e.apply_symm_apply _
  have he : Subgroup.inclusion (CyclicNormCarrier.le_carrier
      (lower sigma f hr L0 hL0 n a ha) (element sigma f hr L0 hL0 n a ha)) (e l) =
      (⟨(m : LangCarrierGeometryR11.Ambient sigma (2 * f) hr), m.property.2⟩ :
        carrier sigma f hr L0 hL0 n a ha) := by
    apply Subtype.ext
    exact congrArg (fun x : lower sigma f hr L0 hL0 n a ha =>
      (x : LangCarrierGeometryR11.Ambient sigma (2 * f) hr)) hl
  have hv := congrArg (fun z : ℂˣ => (z : ℂ)) (hY l)
  rw [he] at hv
  rw [lowerCharacter, OrdinaryIrreducibleCharacter.ofLinearCharacter_character]
  exact hv

include A in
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
    (ell : LangCarrierGeometryR11.Ambient sigma (2 * f) hr ⧸
      LangCarrierGeometryR11.normal sigma (2 * f) hr →* ℂˣ)
    (hell : (ell (CyclicAutomorphismAmbient.generator (automorphism sigma (2 * f) hr)) : ℂ) =
      ((tau (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ)) :
    LinearCharacterGalois.coefficient tau Y =
      (ell.comp ((QuotientGroup.mk' (LangCarrierGeometryR11.normal sigma (2 * f) hr)).comp
        (carrier sigma f hr L0 hL0 n a ha).subtype)) * Y := by
  let M := lower sigma f hr L0 hL0 n a ha
  let h := element sigma f hr L0 hL0 n a ha
  let N := LangCarrierGeometryR11.normal sigma (2 * f) hr
  have hp : h ^ CyclicNormCarrier.period N h ∈ M := by
    rw [LangCarrierGeometryR11.element_period sigma (2 * f) hr L0 hL0 n a ha A.order]
    rw [LangCarrierGeometryR11.element_power]
    exact (lowerEquiv sigma f hr L0 hL0 n a ha n).property
  have hroot : LinearCharacterGalois.closure Y (CyclicNormCarrier.generator M h) = alpha := by
    apply Units.ext
    apply Subtype.ext
    exact (LinearCharacterGalois.closure_coe Y (CyclicNormCarrier.generator M h)).trans hYalpha
  apply G2OriginalOddLangReturnR28.prescribed_line_return N M h
    (LangCarrierGeometryR11.lower_le_normal sigma (2 * f) hr L0 hL0 n a ha)
    (LangCarrierGeometryR11.element_centralizes sigma (2 * f) hr L0 hL0 n a ha) hp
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
        CyclicAutomorphismAmbient.generator (automorphism sigma (2 * f) hr) :=
      (CyclicAutomorphismAmbient.quotientEquiv (automorphism sigma (2 * f) hr)).injective rfl
    apply Units.ext
    change (ell (QuotientGroup.mk' N h) : ℂ) =
      ((CyclotomicKummerCocycle.ratio (LinearCharacterGalois.closure Y
        (CyclicNormCarrier.generator M h)) tau : cyclotomicClosure) : ℂ)
    rw [hq, hroot, CyclotomicKummerCocycle.ratio_val]
    exact hell

end Feit.F4CoxeterCyclicLowerR30
