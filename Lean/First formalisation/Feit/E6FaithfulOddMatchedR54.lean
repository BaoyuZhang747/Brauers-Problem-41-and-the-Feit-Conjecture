import Feit.E6FaithfulOddLowerR54
import Feit.OddDualityTheorem
import Feit.CoverTwoG24FixedOriginalR37
import Feit.OuterSemidirectCentralizerR38
import Feit.CyclicAutomorphismCharacters

/-! Faithful E6, odd field order: select ONE upper by the retained odd-duality
theorem, construct the literal central lower line, and derive shared scalars
and trivial coefficient returns for that same pair. The actual central field,
duality and outer-field geometry remain original internal data. No desired
upper, lower, scalar, return or matched pair is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6FaithfulOddMatchedR54
open CyclicAutomorphismAmbient CyclicNormCarrier E6FaithfulOddLowerR54

variable {N : Type*} [Group N] [Finite N]
  (phi : MulAut N) (rho : OrdinaryIrreducibleCharacter N)
local notation "E" => Ambient phi
local notation "T" => normal phi
local notation "rhoN" => rho.pullbackOfEquiv (MulEquiv.symm (normalEquiv phi))

/-- The original odd-duality selection, with the prescribed normal character
and its exact field unchanged. -/
theorem exists_odd_upper
    (hodd : Odd (orderOf phi)) (hB : BrauerRealisationInput E)
    (hinv : ∀ n, rho.character (phi n) = rho.character n)
    (j : MulAut E) (hj : (T).map j.toMonoidHom = T)
    (hdual : ∀ t : T, (rhoN).character (CharacterExtensions.subgroupAut T j hj t) =
      star ((rhoN).character t))
    (hquot : ∀ a : E, QuotientGroup.mk' T (j a) = QuotientGroup.mk' T a) :
    ∃ X : CharacterExtensions T (Irr.ofOrdinary rhoN),
      X.val.field = rho.field ∧ (∀ a : E, X (j a) = star (X a)) := by
  have hodd' : Odd (Nat.card (E ⧸ T)) := by rwa [CyclicAutomorphismAmbient.quotient_card]
  have hrho : Irr.ofOrdinary rhoN = normalCharacter phi (Irr.ofOrdinary rho) := by
    apply Irr.ext
    intro t
    exact (normalCharacter_apply phi (Irr.ofOrdinary rho) t).symm
  have hi (a : E) (t : T) :
      (Irr.ofOrdinary rhoN) (conjugationAction T a t) = (Irr.ofOrdinary rhoN) t := by
    rw [hrho]
    exact normalCharacter_invariant phi (Irr.ofOrdinary rho) hinv a t
  obtain ⟨X,hXdual,hXfield,_⟩ := CharacterExtensions.odd_duality T
    (Irr.ofOrdinary rhoN) hodd' hB hi j hj hdual hquot
  refine ⟨X,?_,hXdual⟩
  exact hXfield.trans (rho.pullback_field (normalEquiv phi).symm.toMonoidHom
    (normalEquiv phi).symm.surjective)

/-- All original EF4 lower and scalar/return joins are derived for the SAME
upper selected above and the SAME generator-one lower line. -/
theorem exists_same_pair [IsCyclic (Subgroup.center N)]
    (hfaithful : Function.Injective rho.centralCharacter)
    (hcard : Nat.card (Subgroup.center N) = 3)
    (hnonabelian : ¬ IsMulCommutative N)
    (hfield : rho.field = cyclotomicField 3)
    (hodd : Odd (orderOf phi)) (hB : BrauerRealisationInput E)
    (hinv : ∀ n, rho.character (phi n) = rho.character n)
    (houter : ∀ q : Subgroup.zpowers phi,
      q.val ∈ (MulAut.conj : N →* MulAut N).range → q = 1)
    (j : MulAut E) (hj : (T).map j.toMonoidHom = T)
    (hdual : ∀ t : T, (rhoN).character (CharacterExtensions.subgroupAut T j hj t) =
      star ((rhoN).character t))
    (hquot : ∀ a : E, QuotientGroup.mk' T (j a) = QuotientGroup.mk' T a) :
    let g : E := SemidirectProduct.inr (generatorAut phi)
    let H := carrier (embeddedCenter phi) g
    ∃ X : CharacterExtensions T (Irr.ofOrdinary rhoN),
      ∃ Y : H →* ℂˣ, ∃ P : CyclotomicMatchedPairData T H rhoN (conjugationImage T),
        X.val.field = cyclotomicField 3 ∧ P.alpha.field = cyclotomicField 3 ∧
        P.lowerDimension = 1 ∧
        (∀ a : E, (P.upper.character a : ℂ) = X a) ∧
        (∀ h : H, (P.lower.character h : ℂ) = (Y h : ℂ)) ∧
        Y (generator (embeddedCenter phi) g) = 1 ∧
        (∀ z : Subgroup.center N, Y (Subgroup.inclusion
          (le_carrier (embeddedCenter phi) g) (centerEquiv phi z)) = rho.centralCharacter z) := by
  classical
  let g : E := SemidirectProduct.inr (generatorAut phi)
  let M := embeddedCenter phi
  let H := carrier M g
  obtain ⟨X,hXF,_⟩ := exists_odd_upper phi rho hodd hB hinv j hj hdual hquot
  obtain ⟨hinter,Y,hM,hg,hYF⟩ := exists_central_lower phi rho hfaithful hinv hcard
  have hinter' : T ⊓ H = M := (inf_comm T H).trans hinter
  let e : (T ⊓ H : Subgroup E) ≃* M := MulEquiv.subgroupCongr hinter'
  let beta : (T ⊓ H : Subgroup E) →* ℂˣ := (centralLine phi rho).comp e.toMonoidHom
  let alpha := OrdinaryIrreducibleCharacter.ofLinearCharacter beta
  have halpha : alpha.field = cyclotomicField 3 := by
    change characterField alpha.character = _
    have he : alpha.character = (fun z => (centralLine phi rho z : ℂ)) ∘ e := by
      funext x
      exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character beta x
    rw [he, characterField_comp_eq_of_surjective _ _ e.surjective]
    exact centralLine_field phi rho hfaithful hcard
  have hY (m : (T ⊓ H : Subgroup E)) :
      (Y ⟨m.val,m.property.2⟩ : ℂ) = alpha.character m := by
    have he : (Subgroup.inclusion (le_carrier M g) (e m) : H) =
        ⟨m.val,m.property.2⟩ := Subtype.ext rfl
    rw [← he, hM]
    exact (OrdinaryIrreducibleCharacter.ofLinearCharacter_character beta m).symm
  have hnormal : T = (SemidirectProduct.inl : N →* E).range :=
    SemidirectProduct.range_inl_eq_ker_rightHom.symm
  have hcentral : Subgroup.centralizer (T : Set E) = M := by
    rw [hnormal]
    exact OuterSemidirectCentralizerR38.centralizer_normal
      (Subgroup.zpowers phi).subtype houter
  have hcover : T ⊔ H = ⊤ := CyclicNormCarrier.ambient_cover T M g
    (top_unique (fun q _ => generator_spans phi q))
  let geo : MatchedPairGeometry T H := {
    normal := inferInstance
    centralizer_le := hcentral.le.trans (le_carrier M g)
    factor := by
      intro a
      have ha : a ∈ T ⊔ H := by rw [hcover]; trivial
      obtain ⟨n,hn,h,hh,he⟩ := Subgroup.mem_sup_of_normal_left.mp ha
      exact ⟨⟨n,hn⟩,⟨h,hh⟩,he.symm⟩
    lower_proper := by
      apply lt_iff_le_and_ne.mpr
      refine ⟨inf_le_left,?_⟩
      intro heq
      apply hnonabelian
      have hz (n : N) : n ∈ Subgroup.center N := by
        have hm : (SemidirectProduct.inl n : E) ∈ M := by
          rw [← hinter',heq]
          exact (normalEquiv phi n).property
        obtain ⟨z,hz,he⟩ := hm
        exact SemidirectProduct.inl_injective he ▸ hz
      exact ⟨⟨fun a b => Subgroup.mem_center_iff.mp (hz b) a⟩⟩ }
  have hXnormal (t : T) : X.val.realization.character t.val = (rhoN).character t := by
    rw [Irr.realization_character]
    exact X.property t
  have hXoriginal (n : N) : X.val.realization.character (SemidirectProduct.inl n) =
      rho.character n := by
    have h := hXnormal (normalEquiv phi n)
    change X.val.realization.character (SemidirectProduct.inl n) =
      rho.character ((normalEquiv phi).symm (normalEquiv phi n)) at h
    exact h.trans (congrArg rho.character ((normalEquiv phi).symm_apply_apply n))
  have hdegree : (X.val.realization.degree : ℂ) = (rho.degree : ℂ) := by
    simpa only [map_one, OrdinaryIrreducibleCharacter.character_one] using hXoriginal 1
  have hscalar (c : Subgroup.centralizer (T : Set E)) :
      X.val.realization.character c.val / (X.val.realization.degree : ℂ) =
        (Y ⟨c.val,geo.centralizer_le c.property⟩ : ℂ) := by
    obtain ⟨z,hz,he⟩ := hcentral.le c.property
    have hy := hM (centerEquiv phi ⟨z,hz⟩)
    have hsame : (Subgroup.inclusion (le_carrier M g) (centerEquiv phi ⟨z,hz⟩) : H) =
        ⟨c.val,geo.centralizer_le c.property⟩ := Subtype.ext he
    rw [hsame,centralLine_value] at hy
    rw [hy,← he,hXoriginal,hdegree]
    exact (rho.centralCharacter_coe_eq_character_div_degree ⟨z,hz⟩).symm
  have hfixed (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (hsigma : FixesFieldInCyclotomicClosure alpha.field sigma) :
      LinearCharacterGalois.coefficient sigma Y = Y := by
    apply MonoidHom.ext
    intro h
    apply Units.ext
    rw [LinearCharacterGalois.coefficient_coe]
    have hf := hsigma (LinearCharacterGalois.closure Y h) (by
      rw [LinearCharacterGalois.closure_coe,halpha,← hYF]
      exact mem_characterField _ h)
    rw [hf,LinearCharacterGalois.closure_coe]
  have hXfield : X.val.realization.field ≤ alpha.field := by
    rw [Irr.realization_field,halpha,hXF,hfield]
  let Xo := X.val.realization
  have hpair : ∃ P : CyclotomicMatchedPairData T H rhoN (conjugationImage T),
      P.alpha = alpha ∧ P.lowerDimension = 1 ∧
      (∀ a : E, (P.upper.character a : ℂ) = X.val.realization.character a) ∧
      (∀ h : H, (P.lower.character h : ℂ) = (Y h : ℂ)) := by
    run_tac
      let declaration := Lean.mkPrivateNameCore `Feit.CoverTwoG24FixedOriginalR37
        `Feit.CoverTwoG24FixedOriginalR37.same_line_matched
      unless declaration ==
          "_private.Feit.CoverTwoG24FixedOriginalR37.0.Feit.CoverTwoG24FixedOriginalR37.same_line_matched".toName do
        throwError "Unexpected retained same_line_matched private identifier"
      unless (← Lean.getEnv).contains declaration do
        throwError "Retained same_line_matched declaration is unavailable"
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        exact $(Lean.mkIdent declaration) (normal $(Lean.mkIdent `phi)) $(Lean.mkIdent `H)
          ($(Lean.mkIdent `rho).pullbackOfEquiv (normalEquiv $(Lean.mkIdent `phi)).symm)
          $(Lean.mkIdent `Xo) $(Lean.mkIdent `hXnormal)
          $(Lean.mkIdent `Y) $(Lean.mkIdent `alpha) $(Lean.mkIdent `hY) $(Lean.mkIdent `geo)
          $(Lean.mkIdent `hscalar) $(Lean.mkIdent `hXfield) $(Lean.mkIdent `hfixed)
          $(Lean.mkIdent `hB)))
  obtain ⟨P,hPa,hPd,hPX,hPY⟩ := hpair
  refine ⟨X,Y,P,hXF.trans hfield,?_,hPd,?_,hPY,hg,?_⟩
  · rw [hPa]; exact halpha
  · intro a
    exact (hPX a).trans (congrFun X.val.realization_character a)
  · intro z
    exact (hM (centerEquiv phi z)).trans (centralLine_value phi rho z)

end Feit.E6FaithfulOddMatchedR54
