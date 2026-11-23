import Feit.ReeOddCanonicalUpperR37
import Feit.TitsFieldFixedPairR37
import Feit.G2OriginalIsolatedOddR29
import Feit.TrialityC4MatchedPairR33

/-! The original eleven rational and eight Q(i) large-Ree characters.
S and phi are the same original group and positive F2 restriction; r is its
ordinary odd order. FieldRecognition is used only for its generic exact
automorphism-group dictionary. The order-four element is the same element
of G^gamma used in the manuscript. No cubic character is covered here.
Canonical upper characters and the literal lower line are constructed,
then the existing field-fixed pairing theorem retains their exact traces. -/
noncomputable section
set_option Elab.async false
namespace Feit.ReeEasyOriginalR37
open CyclicAutomorphismAmbient TrialityUnipotentNormCarrierR32
open G2OriginalScalarComplementR28 G2OriginalScalarMatchedPairR28

variable {S : Type*} [Group S] [Fintype S] [Nontrivial S]

private theorem original_upper (phi : MulAut S) (r : ℕ) (hr : Odd r)
    (A : G2OriginalIsolatedOddR29.FieldRecognition phi r)
    (chi : Irr S) (hinv : ∀ g, chi (phi g) = chi g)
    (hfield : chi.field ≤ cyclotomicField 4)
    (hB : BrauerRealisationInput (Ambient phi)) :
    ∃ Z : Irr (Ambient phi), Z.field ≤ chi.field ∧
      (∀ g : S, Z (SemidirectProduct.inl g) = chi g) := by
  obtain ⟨Z, hZ, _⟩ := ReeOddCanonicalUpperR37.exists_unique_upper
    (normal phi) (normalCharacter phi chi) hB
    (normalCharacter_invariant phi chi hinv) r hr
    ((quotient_card phi).trans A.order) chi.field hfield
    (normalCharacter_field phi chi).le
  refine ⟨Z.val, hZ, ?_⟩
  intro g
  simpa only [normalEquiv_val, normalCharacter_apply, MulEquiv.symm_apply_apply] using
    Z.property (normalEquiv phi g)

private theorem upper_restriction (phi : MulAut S) (chi : Irr S)
    (Z : Irr (Ambient phi)) (hZ : ∀ g : S, Z (SemidirectProduct.inl g) = chi g) :
    ∀ n : normal phi, Z.realization.character n.val =
      (chi.realization.pullbackOfEquiv (normalEquiv phi).symm).character n := by
  intro n
  obtain ⟨g, rfl⟩ := (normalEquiv phi).surjective n
  change Z.realization.character (SemidirectProduct.inl g) =
    chi.realization.character ((normalEquiv phi).symm (normalEquiv phi g))
  rw [MulEquiv.symm_apply_apply, Irr.realization_character, Irr.realization_character]
  exact hZ g

/-- The rational cases use the literal pure field complement and trivial lower line. -/
theorem rational_same_pair (phi : MulAut S) (r : ℕ) (hr : Odd r)
    (A : G2OriginalIsolatedOddR29.FieldRecognition phi r)
    (chi : Irr S) (hinv : ∀ g, chi (phi g) = chi g) (hchi : chi.field = ⊥)
    (hB : BrauerRealisationInput (Ambient phi)) :
    ∃ Z : Irr (Ambient phi), Z.field ≤ chi.field ∧
      (∀ g : S, Z (SemidirectProduct.inl g) = chi g) ∧
    ∃ P : CyclotomicMatchedPairData (normal phi) (outer phi)
      (chi.realization.pullbackOfEquiv (normalEquiv phi).symm)
      (conjugationImage (normal phi)),
      Nat.card (normal phi ⊓ outer phi : Subgroup (Ambient phi)) = 1 ∧
      P.alpha.field = chi.field ∧ P.lowerDimension = 1 ∧
      (∀ g : Ambient phi, (P.upper.character g : ℂ) = Z g) ∧
      (∀ h : outer phi, (P.lower.character h : ℂ) = 1) := by
  obtain ⟨Z, hZfield, hZ⟩ := original_upper phi r hr A chi hinv
    (by rw [hchi]; exact bot_le) hB
  let alpha := trivialCharacter (G := (normal phi ⊓ outer phi : Subgroup (Ambient phi)))
  have ha : alpha.field = ⊥ := trivialCharacter_field
  have hcover : normal phi ⊔ outer phi = ⊤ := by
    apply top_unique
    intro g _
    obtain ⟨n, h, he⟩ := factor phi g
    rw [he]
    exact (normal phi ⊔ outer phi).mul_mem
      ((le_sup_left : normal phi ≤ normal phi ⊔ outer phi) n.property)
      ((le_sup_right : outer phi ≤ normal phi ⊔ outer phi) h.property)
  have hY : ∀ m : (normal phi ⊓ outer phi : Subgroup (Ambient phi)),
      ((1 : outer phi →* ℂˣ) ⟨m.val, m.property.2⟩ : ℂ) = alpha.character m := by
    intro m
    rw [trivialCharacter_value]
    rfl
  have hYfield : characterField (fun h : outer phi => ((1 : outer phi →* ℂˣ) h : ℂ)) ≤
      alpha.field := by
    apply characterField_le_iff.mpr
    intro h
    exact one_mem _
  obtain ⟨P, hPa, hdim, hupper, hlower⟩ := TitsFieldFixedPairR37.exists_same_pair
    (normal phi) (outer phi) (chi.realization.pullbackOfEquiv (normalEquiv phi).symm)
    Z.realization (upper_restriction phi chi Z hZ) (1 : outer phi →* ℂˣ) alpha hY
    (G2OriginalIsolatedOddR29.centralizer_eq_bot phi r A) hcover (lower_proper phi)
    (by rw [Z.realization_field, ha, ← hchi]; exact hZfield) hYfield hB
  refine ⟨Z, hZfield, hZ, P, ?_, ?_, hdim, ?_, ?_⟩
  · rw [normal_inf_outer]
    exact Subgroup.card_bot
  · rw [hPa, ha, hchi]
  · intro g
    exact (hupper g).trans (congrFun Z.realization_character g)
  · intro h
    exact hlower h

/-- The Q(i) cases retain the same u, the value i on u, and value 1 on phi. -/
theorem imaginary_same_pair (phi : MulAut S) (r : ℕ) (hr : Odd r)
    (A : G2OriginalIsolatedOddR29.FieldRecognition phi r)
    (u : S) (hu : orderOf u = 4) (hfu : phi u = u)
    (chi : Irr S) (hinv : ∀ g, chi (phi g) = chi g)
    (hchi : chi.field = cyclotomicField 4)
    (hB : BrauerRealisationInput (Ambient phi)) :
    ∃ Z : Irr (Ambient phi), Z.field ≤ chi.field ∧
      (∀ g : S, Z (SemidirectProduct.inl g) = chi g) ∧
    ∃ D : TrialityUnipotentC4LineR32.Data phi u 1 1,
    ∃ P : CyclotomicMatchedPairData (normal phi)
      (CyclicNormCarrier.carrier (lower phi u) (word phi 1))
      (chi.realization.pullbackOfEquiv (normalEquiv phi).symm)
      (conjugationImage (normal phi)),
      Nat.card (normal phi ⊓ CyclicNormCarrier.carrier (lower phi u) (word phi 1) :
        Subgroup (Ambient phi)) = 4 ∧
      IsCyclic (normal phi ⊓ CyclicNormCarrier.carrier (lower phi u) (word phi 1) :
        Subgroup (Ambient phi)) ∧
      P.alpha.degree = 1 ∧ Function.Injective P.alpha.character ∧
      P.alpha.field = chi.field ∧ P.lowerDimension = 1 ∧
      (∀ g : Ambient phi, (P.upper.character g : ℂ) = Z g) ∧
      (∀ h, (P.lower.character h : ℂ) = (D.Y h : ℂ)) := by
  obtain ⟨Z, hZfield, hZ⟩ := original_upper phi r hr A chi hinv hchi.le hB
  have hw : word phi 1 ^ r = SemidirectProduct.inl (u ^ 0) := by
    have hg : generatorAut phi ^ r = 1 := by
      apply Subtype.ext
      change phi ^ r = 1
      rw [← A.order]
      exact pow_orderOf_eq_one phi
    change (SemidirectProduct.inr (generatorAut phi)) ^ r = _
    rw [← map_pow, hg, map_one, pow_zero, map_one]
  obtain ⟨D⟩ := TrialityUnipotentC4LineR32.line_of_word_power phi u 1 hu hfu
    (Commute.one_left u) r 0 A.order hw (1 : cyclotomicClosureˣ) (by simp)
  let H := CyclicNormCarrier.carrier (lower phi u) (word phi 1)
  have hc := word_centralizes phi u 1 hfu (Commute.one_left u)
  have hper : CyclicNormCarrier.period (normal phi) (word phi 1) = r := by
    change orderOf (QuotientGroup.mk' (normal phi) (word phi 1)) = r
    rw [quotient_word, generator_order, A.order]
  have hp : word phi 1 ^ CyclicNormCarrier.period (normal phi) (word phi 1) ∈ lower phi u := by
    rw [hper, hw, pow_zero, map_one]
    exact (lower phi u).one_mem
  have hi : normal phi ⊓ H = lower phi u := by
    rw [inf_comm]
    exact CyclicNormCarrier.intersection (normal phi) (lower phi u) (word phi 1)
      (lower_le_normal phi u) hc hp
  let e := MulEquiv.subgroupCongr hi
  let alpha := OrdinaryIrreducibleCharacter.ofLinearCharacter (D.beta.comp e.toMonoidHom)
  have haValue (m : (normal phi ⊓ H : Subgroup (Ambient phi))) :
      alpha.character m = (D.beta (e m) : ℂ) :=
    OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ _
  have haField : alpha.field = cyclotomicField 4 := by
    change characterField alpha.character = _
    have he : alpha.character = (fun m => (D.beta m : ℂ)) ∘ e := funext haValue
    rw [he, characterField_comp_eq_of_surjective _ _ e.surjective]
    exact D.field
  have hY (m : (normal phi ⊓ H : Subgroup (Ambient phi))) :
      (D.Y ⟨m.val, m.property.2⟩ : ℂ) = alpha.character m := by
    rw [haValue]
    have hm : Subgroup.inclusion (CyclicNormCarrier.le_carrier (lower phi u) (word phi 1))
        (e m) = (⟨m.val, m.property.2⟩ : H) := Subtype.ext rfl
    have hv := congrArg (fun b : lower phi u →* ℂˣ => b (e m)) D.restriction
    change D.Y (Subgroup.inclusion (CyclicNormCarrier.le_carrier
      (lower phi u) (word phi 1)) (e m)) = D.beta (e m) at hv
    rw [hm] at hv
    exact congrArg (fun z : ℂˣ => (z : ℂ)) hv
  have hYfield : characterField (fun h => (D.Y h : ℂ)) ≤ alpha.field := by
    rw [haField]
    apply characterField_le_iff.mpr
    intro h
    obtain ⟨m, z, he⟩ := CyclicNormCarrier.exists_zpow (lower phi u) (word phi 1) hc h
    have hh : Subgroup.inclusion (CyclicNormCarrier.le_carrier (lower phi u) (word phi 1)) m *
        CyclicNormCarrier.generator (lower phi u) (word phi 1) ^ z = h := Subtype.ext he
    have hm := congrArg (fun b : lower phi u →* ℂˣ => b m) D.restriction
    change D.Y (Subgroup.inclusion (CyclicNormCarrier.le_carrier (lower phi u) (word phi 1)) m) = D.beta m at hm
    rw [← hh, map_mul, map_zpow, hm, D.generator_value]
    simpa using D.field ▸ mem_characterField (fun m => (D.beta m : ℂ)) m
  have hcentral := G2OriginalIsolatedOddR29.centralizer_eq_bot phi r A
  have hproper : lower phi u < normal phi := by
    refine lt_iff_le_and_ne.mpr ⟨lower_le_normal phi u, ?_⟩
    intro he
    have hz : (SemidirectProduct.inl u : Ambient phi) ∈
        Subgroup.centralizer (normal phi : Set (Ambient phi)) := by
      apply Subgroup.mem_centralizer_iff.mpr
      intro g hg
      rw [← he] at hg
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      exact ((Commute.refl (SemidirectProduct.inl u : Ambient phi)).zpow_left k).eq
    rw [hcentral] at hz
    have hu1 : u = 1 := SemidirectProduct.inl_injective (Subgroup.mem_bot.mp hz)
    rw [hu1, orderOf_one] at hu
    norm_num at hu
  have hcover : normal phi ⊔ H = ⊤ := by
    apply CyclicNormCarrier.ambient_cover
    rw [quotient_word]
    exact top_unique (fun a _ => generator_spans phi a)
  obtain ⟨P, hPa, hdim, hupper, hlower⟩ := TitsFieldFixedPairR37.exists_same_pair
    (normal phi) H (chi.realization.pullbackOfEquiv (normalEquiv phi).symm)
    Z.realization (upper_restriction phi chi Z hZ) D.Y alpha hY hcentral hcover
    (by rw [hi]; exact hproper)
    (by rw [Z.realization_field, haField, ← hchi]; exact hZfield) hYfield hB
  letI : IsCyclic (lower phi u) := by
    change IsCyclic (Subgroup.zpowers (SemidirectProduct.inl u : Ambient phi))
    infer_instance
  refine ⟨Z, hZfield, hZ, D, P, (Nat.card_congr e.toEquiv).trans (lower_card phi u hu),
    e.isCyclic.mpr inferInstance, ?_, ?_, ?_, hdim, ?_, hlower⟩
  · rw [hPa]
    rfl
  · rw [hPa]
    intro a b hab
    apply e.injective
    apply D.faithful
    apply Units.ext
    simpa only [haValue] using hab
  · rw [hPa, haField, hchi]
  · intro g
    exact (hupper g).trans (congrFun Z.realization_character g)

/-- The same original group, character and full inertia have the required realization. -/
theorem original_realization (phi : MulAut S) (r : ℕ) (hr : Odd r)
    (A : G2OriginalIsolatedOddR29.FieldRecognition phi r)
    (u : S) (hu : orderOf u = 4) (hfu : phi u = u)
    (chi : Irr S) (hinv : ∀ g, chi (phi g) = chi g)
    (hchi : chi.field = ⊥ ∨ chi.field = cyclotomicField 4)
    (hB : BrauerRealisationInput (Ambient phi)) :
    ∃ W : CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi),
      W.pair.alpha.field = chi.field ∧
      (Nat.card (W.normal ⊓ W.lower : Subgroup W.ambient) = 1 ∨
       Nat.card (W.normal ⊓ W.lower : Subgroup W.ambient) = 4) := by
  have haction := (G2OriginalIsolatedOddR29.action_image phi r A).trans
    (G2OriginalIsolatedOddR29.stabilizer_eq_top phi r A chi hinv).symm
  rcases hchi with hrat | himag
  · obtain ⟨Z, hfield, hZ, P, hcard, hPa, hdim, hupper, hlower⟩ :=
      rational_same_pair phi r hr A chi hinv hrat hB
    exact ⟨{ ambient := Ambient phi
             normal := normal phi
             lower := outer phi
             normalEquiv := (normalEquiv phi).symm
             actionGroup := conjugationImage (normal phi)
             pair := P
             action_image := haction }, hPa, Or.inl hcard⟩
  · obtain ⟨Z, hfield, hZ, D, P, hcard, hcyclic, hdegree, hfaith, hPa, hdim, hupper, hlower⟩ :=
      imaginary_same_pair phi r hr A u hu hfu chi hinv himag hB
    exact ⟨{ ambient := Ambient phi
             normal := normal phi
             lower := CyclicNormCarrier.carrier (lower phi u) (word phi 1)
             normalEquiv := (normalEquiv phi).symm
             actionGroup := conjugationImage (normal phi)
             pair := P
             action_image := haction }, hPa, Or.inr hcard⟩

end Feit.ReeEasyOriginalR37
