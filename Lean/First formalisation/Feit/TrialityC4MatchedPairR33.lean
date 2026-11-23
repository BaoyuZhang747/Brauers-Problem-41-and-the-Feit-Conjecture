import Feit.TrialityUnipotentC4LineR32
import Feit.OrdinaryFieldMatchedPairR33

/-! The same original triality C4 carrier and its chosen line are matched
with the same upper character. The word-power membership is the already
derived norm calculation in the negative branch, and is proved directly
for the positive word. These are internal construction data, not cited
inputs. No period f is substituted for the actual order of phi. -/
noncomputable section
namespace Feit.TrialityC4MatchedPairR33
open CyclicAutomorphismAmbient TrialityUnipotentNormCarrierR32
open G2OriginalOddMatchedPairR28

variable {S : Type*} [Group S] [Finite S]

theorem positive_word_power (phi : MulAut S) (u : S) :
    word phi 1 ^ orderOf phi ∈ lower phi u := by
  have hg : generatorAut phi ^ orderOf phi = 1 := by
    apply Subtype.ext
    exact pow_orderOf_eq_one phi
  have hw : word phi 1 = SemidirectProduct.inr (generatorAut phi) := rfl
  rw [hw, ← map_pow, hg, map_one]
  exact (lower phi u).one_mem

theorem matched_of_same_upper
    (phi : MulAut S) (u x : S) (hu : orderOf u = 4)
    (hfu : phi u = u) (hx : Commute x u)
    (hfaith : Function.Injective (CyclicLiftSourceTransportR14.action phi))
    (hpower : word phi x ^ orderOf phi ∈ lower phi u)
    (alpha : cyclotomicClosureˣ)
    (D : TrialityUnipotentC4LineR32.Data phi u x alpha)
    (chi : Irr S) (Z : Irr (Ambient phi))
    (hZn : ∀ g : S, Z (SemidirectProduct.inl g) = chi g)
    (hBA : BrauerRealisationInput (Ambient phi))
    (hBH : BrauerRealisationInput (CyclicNormCarrier.carrier (lower phi u) (word phi x)))
    (hreturns : ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure (cyclotomicField 4) tau →
      ∃ ell : Ambient phi ⧸ normal phi →* ℂˣ,
        Irr.galoisConjugate hBA tau Z = Z.twist
          (ell.comp (QuotientGroup.mk' (normal phi))) ∧
        ell (CyclicAutomorphismAmbient.generator phi) =
          CyclotomicKummerCocycle.complexRatio alpha tau) :
    ∃ P : CyclotomicMatchedPairData (normal phi)
      (CyclicNormCarrier.carrier (lower phi u) (word phi x))
      (chi.realization.pullbackOfEquiv (normalEquiv phi).symm)
      (conjugationImage (normal phi)),
      Nat.card (normal phi ⊓ CyclicNormCarrier.carrier (lower phi u) (word phi x) :
        Subgroup (Ambient phi)) = 4 ∧
      IsCyclic (normal phi ⊓ CyclicNormCarrier.carrier (lower phi u) (word phi x) :
        Subgroup (Ambient phi)) ∧
      P.alpha.degree = 1 ∧ Function.Injective P.alpha.character ∧
      P.alpha.field = cyclotomicField 4 := by
  let H := CyclicNormCarrier.carrier (lower phi u) (word phi x)
  have hc := word_centralizes phi u x hfu hx
  have hper : CyclicNormCarrier.period (normal phi) (word phi x) = orderOf phi := by
    change orderOf (QuotientGroup.mk' (normal phi) (word phi x)) = orderOf phi
    rw [quotient_word, generator_order]
  have hp : word phi x ^ CyclicNormCarrier.period (normal phi) (word phi x) ∈ lower phi u := by
    simpa only [hper] using hpower
  have hi : normal phi ⊓ H = lower phi u := by
    rw [inf_comm]
    exact CyclicNormCarrier.intersection (normal phi) (lower phi u) (word phi x)
      (lower_le_normal phi u) hc hp
  let e := MulEquiv.subgroupCongr hi
  have hcentral : Subgroup.centralizer (normal phi : Set (Ambient phi)) = ⊥ := by
    rw [← conjugationAction_ker, MonoidHom.ker_eq_bot_iff]
    intro a b hab
    apply hfaith
    exact congrArg (MulAut.congr (normalEquiv phi).symm) hab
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
  let geo : MatchedPairGeometry (normal phi) H := {
    normal := inferInstance
    centralizer_le := by rw [hcentral]; exact bot_le
    factor := CentralInflationSourceR11.factor_of_sup_top _ _ hcover
    lower_proper := by rw [hi]; exact hproper }
  let low := OrdinaryIrreducibleCharacter.ofLinearCharacter (D.beta.comp e.toMonoidHom)
  have hlowValue (m : (normal phi ⊓ H : Subgroup (Ambient phi))) :
      low.character m = (D.beta (e m) : ℂ) :=
    OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ _
  have hlowField : low.field = cyclotomicField 4 := by
    change characterField low.character = _
    have heq : low.character = (fun m => (D.beta m : ℂ)) ∘ e := funext hlowValue
    rw [heq, characterField_comp_eq_of_surjective _ _ e.surjective]
    exact D.field
  have hY (m : (normal phi ⊓ H : Subgroup (Ambient phi))) :
      (D.Y ⟨(m : Ambient phi), m.property.2⟩ : ℂ) = low.character m := by
    rw [hlowValue]
    have hm : Subgroup.inclusion (CyclicNormCarrier.le_carrier
        (lower phi u) (word phi x)) (e m) =
        (⟨(m : Ambient phi), m.property.2⟩ : H) := Subtype.ext rfl
    have hv := congrArg (fun b : lower phi u →* ℂˣ => b (e m)) D.restriction
    change D.Y (Subgroup.inclusion (CyclicNormCarrier.le_carrier
      (lower phi u) (word phi x)) (e m)) = D.beta (e m) at hv
    rw [hm] at hv
    exact congrArg (fun z : ℂˣ => (z : ℂ)) hv
  let theta := chi.realization.pullbackOfEquiv (normalEquiv phi).symm
  let R0 := (hBA.realise Z.realization).representation
  let T0 := (hBH.realise (linearIrr D.Y).realization).representation
  have hR : ∀ n : normal phi, (R0.character (n : Ambient phi) : ℂ) = theta.character n := by
    intro n
    obtain ⟨g, rfl⟩ := (normalEquiv phi).surjective n
    calc
      (R0.character (normalEquiv phi g : Ambient phi) : ℂ) =
          Z.realization.character (normalEquiv phi g : Ambient phi) :=
        (hBA.realise Z.realization).affords _
      _ = Z (SemidirectProduct.inl g) := congrFun Z.realization_character _
      _ = chi g := hZn g
      _ = theta.character (normalEquiv phi g) := by
        change chi g = chi.realization.character ((normalEquiv phi).symm (normalEquiv phi g))
        rw [MulEquiv.symm_apply_apply, Irr.realization_character]
  have hT : ∀ m : (normal phi ⊓ H : Subgroup (Ambient phi)),
      (T0.character ⟨(m : Ambient phi), m.property.2⟩ : ℂ) = low.character m := by
    intro m
    exact ((hBH.realise (linearIrr D.Y).realization).affords _).trans
      ((congrFun (linearIrr D.Y).realization_character _).trans
        ((linearIrr_value D.Y _).trans (hY m)))
  have hc1 (d : Subgroup.centralizer (normal phi : Set (Ambient phi))) : (d : Ambient phi) = 1 := by
    apply Subgroup.mem_bot.mp
    rw [← hcentral]
    exact d.property
  let P : CyclotomicMatchedPairData (normal phi) H theta (conjugationImage (normal phi)) :=
    cyclotomicMatchedPairOfRepresentations (normal phi) H theta low geo R0 T0 hR hT
      (1 : Subgroup.centralizer (normal phi : Set (Ambient phi)) →* cyclotomicClosureˣ)
      (by intro d v; rw [hc1 d, map_one]; simp)
      (by
        intro d v
        have hd : (⟨(d : Ambient phi), geo.centralizer_le d.property⟩ : H) = 1 := Subtype.ext (hc1 d)
        rw [hd, map_one]
        simp)
      (by
        intro tau hfix
        have hfix4 : FixesFieldInCyclotomicClosure (cyclotomicField 4) tau := by
          change FixesFieldInCyclotomicClosure low.field tau at hfix
          rwa [hlowField] at hfix
        obtain ⟨ell, hZ, hell⟩ := hreturns tau hfix4
        obtain ⟨Q, _⟩ := QuotientCharacterCommonReturnR11.exists_common_return
          (normal phi) H Z (linearIrr D.Y) hBA hBH tau ell hZ
          (linear_galois_twist D.Y
            (ell.comp ((QuotientGroup.mk' (normal phi)).comp H.subtype)) hBH tau
            (D.returns tau hfix4 ell hell))
        exact ⟨Q⟩)
  letI : IsCyclic (lower phi u) := by
    change IsCyclic (Subgroup.zpowers (SemidirectProduct.inl u : Ambient phi))
    infer_instance
  refine ⟨P, (Nat.card_congr e.toEquiv).trans (lower_card phi u hu),
    e.isCyclic.mpr inferInstance, ?_, ?_, hlowField⟩
  · rfl
  · change Function.Injective low.character
    intro a b hab
    apply e.injective
    apply D.faithful
    apply Units.ext
    simpa only [hlowValue] using hab

end Feit.TrialityC4MatchedPairR33
