import Feit.SplitDProductExtensionsR37
import Feit.SplitDOriginalFieldFactorR38
import Feit.SplitDOriginalGraphFactorR38
import Feit.SplitDSameOriginalMatchedR38
import Feit.TitsAutomorphismGeometryR37

/-! Same-original split-D composition. The native ordinary-f HC output is an
intermediate cut; the outer toral/non-toral application remains a separate gate.
No desired common return, lower field, properness or centralizer is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.SplitDOriginalMatchedR38
open CharacterExtensions

private theorem original_normal_centralizer
    {S F Gamma : Type*} [Group S] [Group F] [Group Gamma]
    [IsSimpleGroup S] (hnonabelian : ¬ IsMulCommutative S)
    (rho : F × Gamma →* MulAut S) (A : Subgroup (MulAut S))
    (E : S ⋊[rho] (F × Gamma) ≃* A)
    (hE : ∀ s : S, (E (SemidirectProduct.inl s) : MulAut S) = MulAut.conj s) :
    let q : A →* F × Gamma := SemidirectProduct.rightHom.comp E.symm.toMonoidHom
    Subgroup.centralizer (q.ker : Set A) = ⊥ := by
  dsimp only
  let q : A →* F × Gamma := SemidirectProduct.rightHom.comp E.symm.toMonoidHom
  have hcentral := (TitsAutomorphismGeometryR37.center_and_inner_centralizer
    S hnonabelian).2.2
  apply le_bot_iff.mp
  intro z hz
  have hza : (z : MulAut S) ∈
      Subgroup.centralizer (innerAutomorphisms S : Set (MulAut S)) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro g hg
    obtain ⟨s, rfl⟩ := hg
    have hn : E (SemidirectProduct.inl s) ∈ q.ker := by
      change q (E (SemidirectProduct.inl s)) = 1
      simp only [q, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply, SemidirectProduct.rightHom_inl]
    have hc := Subgroup.mem_centralizer_iff.mp hz _ hn
    have hc' := congrArg (fun a : A => (a : MulAut S)) hc
    simpa only [Subgroup.coe_mul, hE] using hc'
  rw [hcentral] at hza
  exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp hza))

private theorem original_lower_line
    {S A : Type*} [Group S] [Finite S] [Group A]
    (phi : MulAut S) (u : S) (hu : orderOf u = 4)
    (lift : CyclicAutomorphismAmbient.Ambient phi →* A)
    (hlift : Function.Injective lift) (uA : A)
    (hliftu : lift (SemidirectProduct.inl u) = uA) :
    ∃ beta : Subgroup.zpowers uA →* ℂˣ, Function.Injective beta ∧
      characterField (fun g => (beta g : ℂ)) = cyclotomicField 4 ∧
      (beta ⟨uA, Subgroup.mem_zpowers uA⟩ : ℂ) = Complex.I := by
  let L0 := TrialityUnipotentNormCarrierR32.lower phi u
  have hm : L0.map lift = Subgroup.zpowers uA := by
    change (Subgroup.zpowers (SemidirectProduct.inl u)).map lift = _
    rw [MonoidHom.map_zpowers, hliftu]
  let eL : L0 ≃* Subgroup.zpowers uA :=
    (L0.equivMapOfInjective lift hlift).trans (MulEquiv.subgroupCongr hm)
  have hegen : eL (TrialityUnipotentC4LineR32.lowerGenerator phi u) =
      ⟨uA, Subgroup.mem_zpowers uA⟩ := by
    apply Subtype.ext
    exact hliftu
  obtain ⟨beta0, hb, hfield, hI⟩ :=
    TrialityUnipotentC4LineR32.exists_fourth_line phi u hu
  let beta := beta0.comp eL.symm.toMonoidHom
  refine ⟨beta, hb.comp eL.symm.injective, ?_, ?_⟩
  · change characterField ((fun g : L0 => (beta0 g : ℂ)) ∘ eL.symm) = _
    rw [characterField_comp_eq_of_surjective _ _ eL.symm.surjective]
    exact hfield
  · change (beta0 (eL.symm ⟨uA, Subgroup.mem_zpowers uA⟩) : ℂ) = Complex.I
    rw [← hegen, eL.symm_apply_apply]
    exact hI

section OriginalMatched
variable {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
  (hnonabelian : ¬ IsMulCommutative S)
  (phi : MulAut S) (Gamma : Subgroup (Equiv.Perm (Fin 3)))
  (rho : Subgroup.zpowers phi × Gamma →* MulAut S)
  (hfieldAction : ∀ z : Subgroup.zpowers phi, rho (z, 1) = (z : MulAut S))
  (A : Subgroup (MulAut S))
  (E : S ⋊[rho] (Subgroup.zpowers phi × Gamma) ≃* A)
  (hE : ∀ s : S, (E (SemidirectProduct.inl s) : MulAut S) = MulAut.conj s)

local notation "q" => SemidirectProduct.rightHom.comp E.symm.toMonoidHom
local notation "N" => MonoidHom.ker q
local notation "e0" => QuotientGroup.quotientKerEquivOfSurjective q
  (SemidirectProduct.rightHom_surjective.comp E.symm.surjective)
local notation "i1" => MonoidHom.comp (MulEquiv.toMonoidHom (MulEquiv.symm e0))
  (MonoidHom.prod (MonoidHom.id (Subgroup.zpowers phi)) (1 : Subgroup.zpowers phi →* Gamma))
local notation "G" => MonoidHom.prod (1 : Gamma →* Subgroup.zpowers phi) (MonoidHom.id Gamma)
local notation "rhoG" => rho.comp G
local notation "i2" => MonoidHom.comp (MulEquiv.toMonoidHom (MulEquiv.symm e0)) G
local notation "E1" => MonoidHom.range i1
local notation "E2" => MonoidHom.range i2
local notation "B1" => quotientPreimage N E1
local notation "B2" => quotientPreimage N E2

set_option maxHeartbeats 1600000 in
include hnonabelian hfieldAction hE in
/-- Native composition after the SAME ordinary-f HC output has been obtained.
Z and hreturns are that native intermediate, never additional published inputs.
The upper twist, lower line and original full inertia are each fixed once. -/
theorem matched_from_native_field
    (chi : Irr S) (hchi : chi.field = ⊥) (theta : Irr N)
    (htheta : ∀ n : N, theta n = chi (E.symm (n : A)).left)
    (X0 : CharacterExtensions N theta)
    (Z : Irr (CyclicAutomorphismAmbient.Ambient phi))
    (hZ : ∀ s, Z (SemidirectProduct.inl s) = chi s)
    (alpha : cyclotomicClosureˣ)
    (hAmbient : BrauerRealisationInput (CyclicAutomorphismAmbient.Ambient phi))
    (hA : BrauerRealisationInput A)
    (hB1 : BrauerRealisationInput B1) (hB2 : BrauerRealisationInput B2)
    (hMiddle : BrauerRealisationInput (S3SemidirectParityR11.middle Gamma rhoG))
    (hinv : ∀ g : Gamma, ∀ s : S, chi (rhoG g s) = chi s)
    (hloc : ∀ J : Subgroup Gamma, Nat.card J = 2 →
      ∃ W : Irr (S ⋊[S3SemidirectParityR11.restrictedAction Gamma rhoG J] J),
        W.field = ⊥ ∧ ∀ s : S, W (SemidirectProduct.inl s) = chi s)
    (hreturns : ∀ sigma : (IntermediateField.restrict
        (cyclotomicField_le_closure (by decide : 0 < 4))).fixingSubgroup,
      ∃ ell : CyclicAutomorphismAmbient.Ambient phi ⧸
          CyclicAutomorphismAmbient.normal phi →* ℂˣ,
        Irr.galoisConjugate hAmbient sigma.val Z =
          Z.twist (ell.comp (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal phi))) ∧
        (ell (CyclicAutomorphismAmbient.generator phi) : ℂ) =
          ((sigma.val (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ))
    (u x : S) (hu : orderOf u = 4) (hfu : phi u = u) (hx : Commute x u)
    (hgu : ∀ g : Gamma, rho (1, g) u = u)
    (hgx : ∀ g : Gamma, rho (1, g) x = x)
    (f n : ℕ) (hf : orderOf phi = f)
    (hword : TrialityUnipotentNormCarrierR32.word phi x ^ f =
      SemidirectProduct.inl (u ^ n))
    (halpha : ((alpha : cyclotomicClosure) : ℂ) ^ f = Complex.I ^ n) :
    let uA := E (SemidirectProduct.inl u)
    let L := Subgroup.zpowers uA
    let h := E ⟨x, (CyclicAutomorphismAmbient.generatorAut phi, 1)⟩
    let j : Gamma →* A := E.toMonoidHom.comp (SemidirectProduct.inr.comp G)
    let H := CyclicNormCarrier.carrier L h ⊔ j.range
    ∃ ell : A ⧸ N →* ℂˣ,
      let R := (hA.realise (ell • X0).val.realization).representation
      ∃ Y : H →* ℂˣ, ∃ P : CyclotomicMatchedPairData N H theta.realization
        (conjugationImage N),
        Nat.card (N ⊓ H : Subgroup A) = 4 ∧ IsCyclic (N ⊓ H : Subgroup A) ∧
        P.alpha.degree = 1 ∧ Function.Injective P.alpha.character ∧
        P.alpha.field = cyclotomicField 4 ∧
        P.upperDimension = (ell • X0).val.realization.degree ∧ HEq P.upper R ∧
        P.lowerDimension = 1 ∧ HEq P.lower (CyclotomicLinearCharacter.representation Y) := by
  classical
  dsimp only
  let K := cyclotomicField 4
  have hK : K ≤ cyclotomicClosure := cyclotomicField_le_closure (by decide : 0 < 4)
  have hthetaK : theta.field ≤ K := by
    apply characterField_le_iff.mpr
    intro v
    rw [htheta]
    apply (show chi.field ≤ K by rw [hchi]; exact bot_le)
    exact mem_characterField chi _
  obtain ⟨a, eF, ha, hEF, Y1, hY1, ell1, hfield, hgenerator⟩ :=
    SplitDOriginalFieldFactorR38.field_factor_extension phi rho hfieldAction E
      chi theta htheta Z hZ K hK hthetaK alpha hAmbient hB1 hreturns
  obtain ⟨eG, hEG, ZG, hZGfield, hZG, Y2, hY2, hY2field, hgraph⟩ :=
    SplitDOriginalGraphFactorR38.graph_factor_extension phi Gamma rho E
      chi theta htheta hMiddle hchi hinv hloc
  have hG : Function.Injective (G : Gamma → Subgroup.zpowers phi × Gamma) := by
    intro g k hgk
    exact congrArg Prod.snd hgk
  have hi2 : Function.Injective i2 :=
    (MulEquiv.injective (MulEquiv.symm e0)).comp hG
  let b : Gamma ≃* E2 := MonoidHom.ofInjective hi2
  have hb (g : Gamma) : (b g : A ⧸ N) = (e0).symm (1, g) := rfl
  let e : A ⧸ N ≃* E1 × E2 := (e0).trans (MulEquiv.prodCongr a b)
  have he1 (v : E1) : e (v : A ⧸ N) = (v, 1) := by
    obtain ⟨z, rfl⟩ := a.surjective v
    change (a (e0 (a z : A ⧸ N)).1, b (e0 (a z : A ⧸ N)).2) = (a z, 1)
    rw [ha, (e0).apply_symm_apply, map_one]
  have he2 (g : E2) : e (g : A ⧸ N) = (1, g) := by
    obtain ⟨z, rfl⟩ := b.surjective g
    change (a (e0 (b z : A ⧸ N)).1, b (e0 (b z : A ⧸ N)).2) = (1, b z)
    have hpoint : (e0) (b z : A ⧸ N) = (1, z) :=
      (congrArg (fun v : A ⧸ N => (e0) v) (hb z)).trans
        (MulEquiv.apply_symm_apply e0 (1, z))
    exact (congrArg (fun v : Subgroup.zpowers phi × Gamma => (a v.1, b v.2)) hpoint).trans
      (congrArg (fun t : E1 => (t, b z)) (map_one a))
  obtain ⟨ell, hRestr1, hRestr2⟩ :=
    SplitDProductExtensionsR37.exists_twist_restrictions N theta E1 E2 e he1 he2 X0 Y1 Y2
  let X : CharacterExtensions N theta := ell • X0
  have hfieldX (sigma : (IntermediateField.restrict hK).fixingSubgroup) := hfield sigma
  rw [← hRestr1] at hfieldX
  have hgraphX (sigma : (IntermediateField.restrict hK).fixingSubgroup) :=
    hgraph hB2 sigma.val (by
      rw [normalCharacter_field]
      exact ExtensionGaloisCocycleAction.fixes_theta N theta K hK hthetaK sigma)
  rw [← hRestr2] at hgraphX
  let uA := E (SemidirectProduct.inl u)
  let L := Subgroup.zpowers uA
  let h := E ⟨x, (CyclicAutomorphismAmbient.generatorAut phi, 1)⟩
  let j : Gamma →* A := E.toMonoidHom.comp (SemidirectProduct.inr.comp G)
  obtain ⟨huA, hLN, hc, hperiod, hpower, hjL, hjh, _⟩ :=
    SplitDOriginalFullInertiaR38.same_word_full_inertia phi rho hfieldAction E
      u x hu hfu hx hgu hgx f n hf hword
  let t := a (CyclicAutomorphismAmbient.generatorAut phi)
  have ht : Subgroup.zpowers t = ⊤ := by
    apply top_unique
    intro v _
    obtain ⟨z, rfl⟩ := a.surjective v
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp z.property
    have hz : CyclicAutomorphismAmbient.generatorAut phi ^ k = z := Subtype.ext hk
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, by rw [← map_zpow, hz]⟩
  have hqword : e0 (QuotientGroup.mk' N h) =
      (CyclicAutomorphismAmbient.generatorAut phi, 1) := by
    change q h = _
    simp only [h, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply]
    rfl
  have heh : e (QuotientGroup.mk' N h) = (t, 1) := by
    change (a (e0 (QuotientGroup.mk' N h)).1, b (e0 (QuotientGroup.mk' N h)).2) = _
    rw [hqword, map_one]
  let jA : E2 →* A := j.comp b.symm.toMonoidHom
  have hej (g : E2) : e (QuotientGroup.mk' N (jA g)) = (1, g) := by
    have hqj : e0 (QuotientGroup.mk' N (jA g)) = (1, b.symm g) := by
      change q (j (b.symm g)) = _
      simp only [j, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply]
      rfl
    change (a (e0 (QuotientGroup.mk' N (jA g))).1,
      b (e0 (QuotientGroup.mk' N (jA g))).2) = _
    rw [hqj, map_one, b.apply_symm_apply]
  have hjArange : jA.range = j.range := by
    ext v
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨b.symm g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨b g, by simp only [jA, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, b.symm_apply_apply]⟩
  let lift : CyclicAutomorphismAmbient.Ambient phi →* A :=
    (B1).subtype.comp eF.toMonoidHom
  have hlift : Function.Injective lift := Subtype.val_injective.comp eF.injective
  have hliftu : lift (SemidirectProduct.inl u) = uA := hEF _
  obtain ⟨beta, hbetaFaithful, hbetaField, hbetaI⟩ :=
    original_lower_line phi u hu lift hlift uA hliftu
  have hbetaK (v : L) : (beta v : ℂ) ∈ K := by
    change (beta v : ℂ) ∈ cyclotomicField 4
    rw [← hbetaField]
    exact mem_characterField _ v
  have hp : h ^ CyclicNormCarrier.period N h ∈ L := by
    rw [hperiod, hpower]
    exact L.pow_mem (Subgroup.mem_zpowers uA) n
  have hbetaPower :
      Units.map cyclotomicClosure.subtype.toMonoidHom alpha ^ CyclicNormCarrier.period N h =
        beta ⟨h ^ CyclicNormCarrier.period N h, hp⟩ := by
    have hv : (⟨h ^ CyclicNormCarrier.period N h, hp⟩ : L) =
        (⟨uA, Subgroup.mem_zpowers uA⟩ : L) ^ n := by
      apply Subtype.ext
      change h ^ CyclicNormCarrier.period N h = uA ^ n
      rw [hperiod, hpower]
    apply Units.ext
    change ((alpha : cyclotomicClosure) : ℂ) ^ CyclicNormCarrier.period N h = _
    rw [hv, map_pow, Units.val_pow_eq_pow_val, hbetaI, hperiod, halpha]
  have hcentral : Subgroup.centralizer (N : Set A) = ⊥ :=
    original_normal_centralizer hnonabelian rho A E hE
  let R := (hA.realise X.val.realization).representation
  have hR (v : A) : (R.character v : ℂ) = X v := by
    exact ((hA.realise X.val.realization).affords v).trans (congrFun (Irr.realization_character X.val) v)
  have hmatched := SplitDSameOriginalMatchedR38.exists_same_original_matched_pair
    N L hLN h hc hp E1 E2 e he1 he2 t ht heh jA hej
    (fun g => hjL (b.symm g)) (fun g => hjh (b.symm g)) theta X K hK hthetaK
    beta hbetaK alpha hbetaPower hA hB1 hB2 ell1 hfieldX hgraphX hgenerator
    uA huA rfl hcentral hbetaFaithful hbetaField R hR
  let resultOnRange (J : Subgroup A) : Prop :=
    let H : Subgroup A := CyclicNormCarrier.carrier L h ⊔ J
    ∃ Y : H →* ℂˣ, ∃ P : CyclotomicMatchedPairData N H theta.realization
      (conjugationImage N),
      Nat.card (N ⊓ H : Subgroup A) = 4 ∧ IsCyclic (N ⊓ H : Subgroup A) ∧
      P.alpha.degree = 1 ∧ Function.Injective P.alpha.character ∧
      P.alpha.field = K ∧ P.upperDimension = X.val.realization.degree ∧
      HEq P.upper R ∧ P.lowerDimension = 1 ∧
      HEq P.lower (CyclotomicLinearCharacter.representation Y)
  have hresult : resultOnRange jA.range := hmatched
  refine ⟨ell, ?_⟩
  exact Eq.mp (congrArg resultOnRange hjArange) hresult
end OriginalMatched

end Feit.SplitDOriginalMatchedR38
