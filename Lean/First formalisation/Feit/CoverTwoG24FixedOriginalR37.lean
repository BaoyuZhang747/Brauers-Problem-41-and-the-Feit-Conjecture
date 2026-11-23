import Feit.FixedCoverCarrierOriginalR36
import Feit.FixedCoverCarrierScalarR36
import Feit.DoubleCoverAutomorphismCasesR36
import Feit.CyclicAutomorphismCharacters
import Feit.CyclicCentreInnerMatchedPairR12
import Feit.CoprimeMultiplicitySourceGeometryR2
import Feit.CentralizerScalar
import Feit.OrdinaryFixedRealizationR2
import Feit.CyclotomicLinearCharacter
import Feit.CyclotomicMatchedConstructor

/-! The eight fixed-character branches use one native carrier line and the
same prescribed upper extension. The field bounds are proved separately
from the table fields; no coefficient return or scalar action is an input. -/
noncomputable section
namespace Feit.CoverTwoG24FixedOriginalR37

private theorem same_line_matched
    {E : Type*} [Group E] [Finite E] (T H : Subgroup E) [T.Normal]
    (rho : OrdinaryIrreducibleCharacter T) (X : OrdinaryIrreducibleCharacter E)
    (hX : ∀ t : T, X.character t.val = rho.character t)
    (Y : H →* ℂˣ) (alpha : OrdinaryIrreducibleCharacter (T ⊓ H : Subgroup E))
    (hY : ∀ m : (T ⊓ H : Subgroup E), (Y ⟨m.val, m.property.2⟩ : ℂ) = alpha.character m)
    (geo : MatchedPairGeometry T H)
    (hscalar : ∀ c : Subgroup.centralizer (T : Set E),
      X.character c.val / (X.degree : ℂ) = (Y ⟨c.val, geo.centralizer_le c.property⟩ : ℂ))
    (hfield : X.field ≤ alpha.field)
    (hYfixed : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure alpha.field sigma → LinearCharacterGalois.coefficient sigma Y = Y)
    (hB : BrauerRealisationInput E) :
    ∃ P : CyclotomicMatchedPairData T H rho (conjugationImage T),
      P.alpha = alpha ∧ P.lowerDimension = 1 ∧
      (∀ g : E, (P.upper.character g : ℂ) = X.character g) ∧
      (∀ h : H, (P.lower.character h : ℂ) = (Y h : ℂ)) := by
  letI : Representation.IsIrreducible (X.representation.comp T.subtype) :=
    CoprimeMultiplicitySourceGeometryR2.prescribed_normal_irreducible T X rho hX
  let R := (hB.realise X).representation
  let S := CyclotomicLinearCharacter.representation Y
  let j : Subgroup.centralizer (T : Set E) →* H := Subgroup.inclusion geo.centralizer_le
  let mu := (LinearCharacterGalois.closure Y).comp j
  have hRs (c : Subgroup.centralizer (T : Set E)) :
      R c.val = (mu c : cyclotomicClosure) •
        (1 : Module.End cyclotomicClosure (Fin X.degree → cyclotomicClosure)) := by
    apply OrdinaryFixedRealizationR2.scalar X hB c.val (mu c)
    have hmu : (CentralizerScalar.character T X.representation c : ℂ) = (Y (j c) : ℂ) := by
      have ht : X.character c.val / (X.degree : ℂ) =
          (CentralizerScalar.character T X.representation c : ℂ) := by
        simpa only [OrdinaryIrreducibleCharacter.character, OrdinaryIrreducibleCharacter.degree,
          Module.finrank_pi, Fintype.card_fin] using
          CentralizerScalar.normalized_trace T X.representation c
      exact ht.symm.trans (hscalar c)
    rw [CentralizerScalar.representation_eq_scalar T X.representation c, hmu]
    simp only [mu, MonoidHom.comp_apply, LinearCharacterGalois.closure_coe]
  let P := cyclotomicMatchedPairOfRepresentations T H rho alpha geo R S
    (fun t => ((hB.realise X).affords t.val).trans (hX t))
    (fun m => (CyclotomicLinearCharacter.character_coe Y _).trans (hY m)) mu
    (fun c v => by rw [hRs c]; rfl)
    (fun _ _ => rfl)
    (by
      intro sigma hsigma
      have hF : FixesFieldInCyclotomicClosure X.field sigma := fun z hz => hsigma z (hfield hz)
      have hfix : Irr.galoisConjugate hB sigma (Irr.ofOrdinary X) = Irr.ofOrdinary X :=
        (Irr.galoisConjugate_eq_self_iff hB sigma (Irr.ofOrdinary X)).mpr
          (by simpa only [Irr.field_ofOrdinary] using hF)
      obtain ⟨u, hu⟩ := OrdinaryFixedRealizationR2.matrix_return X hB sigma 1
        (by simpa only [Irr.twist_one] using hfix)
      refine ⟨{
        returnCharacter := 1
        upperConjugator := u
        lowerConjugator := 1
        upper_return := ?_
        lower_return := ?_ }⟩
      · intro g
        have hc : (LinearCharacterGalois.closure (1 : E →* ℂˣ) g : cyclotomicClosure) = 1 := by
          apply Subtype.ext
          simp only [LinearCharacterGalois.closure_coe, MonoidHom.one_apply, Units.val_one,
            IntermediateField.coe_one]
        simpa only [hc, MonoidHom.one_apply, Units.val_one, one_smul] using hu g
      · intro h
        have hy := CyclotomicLinearCharacter.coefficient_return Y sigma 1
          ((hYfixed sigma hsigma).trans (one_mul Y).symm) h
        have hc : (LinearCharacterGalois.closure (1 : H →* ℂˣ) h : cyclotomicClosure) = 1 := by
          apply Subtype.ext
          simp only [LinearCharacterGalois.closure_coe, MonoidHom.one_apply, Units.val_one,
            IntermediateField.coe_one]
        simpa only [hc, Units.val_one, Matrix.one_mul, Matrix.mul_one,
          MonoidHom.one_apply, one_smul] using hy)
  exact ⟨P, rfl, rfl, (hB.realise X).affords, CyclotomicLinearCharacter.character_coe Y⟩

open CyclicAutomorphismAmbient

variable {N : Type*} [Group N] [Finite N] [Nontrivial N] [Group.IsPerfect N]

/-- Lift the SAME quotient element to the actual derived preimage, preserving
its order. Perfectness of the derived group is reused from fixed_cover. -/
theorem derived_element
    (U : Subgroup (N ⧸ Subgroup.center N)) [Group.IsPerfect U]
    (hM : FixedCoverDerivedR36.TrivialMultiplierInput U)
    (u : U) :
    ∃ x : commutator (U.comap (QuotientGroup.mk' (Subgroup.center N))),
      QuotientGroup.mk' (Subgroup.center N)
        (((x : U.comap (QuotientGroup.mk' (Subgroup.center N))) : N)) = u ∧
      orderOf (((x : U.comap (QuotientGroup.mk' (Subgroup.center N))) : N)) =
        orderOf u := by
  let K := U.comap (QuotientGroup.mk' (Subgroup.center N))
  let p := FixedCoverDerivedR36.preimageProjection U
  have hp : Function.Surjective p := by
    intro v
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (Subgroup.center N) v.val
    refine ⟨⟨g, ?_⟩, Subtype.ext hg⟩
    change QuotientGroup.mk' (Subgroup.center N) g ∈ U
    rw [hg]
    exact v.property
  obtain ⟨_, hperfect, _, _, _⟩ := FixedCoverDerivedR36.fixed_cover U hM (1 : MulAut N)
    (fun _ _ => rfl)
  letI : Group.IsPerfect (commutator K) := hperfect
  let q : commutator K →* U := p.comp (commutator K).subtype
  have hmap : (commutator K).map p = ⊤ := by
    rw [map_commutator_eq, MonoidHom.range_eq_top_of_surjective _ hp]
    exact Group.IsPerfect.commutator_eq_top
  have hq : Function.Surjective q := by
    intro v
    have hv : v ∈ (commutator K).map p := by rw [hmap]; trivial
    obtain ⟨d, hd, hv⟩ := hv
    exact ⟨⟨d, hd⟩, hv⟩
  have hcentral : q.ker ≤ Subgroup.center (commutator K) := by
    intro d hd
    have hz : (((d : K) : N)) ∈ Subgroup.center N := by
      apply (QuotientGroup.eq_one_iff _).mp
      exact congrArg Subtype.val (show q d = 1 from hd)
    apply Subgroup.mem_center_iff.mpr
    intro a
    apply Subtype.ext
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp hz ((a : K) : N)
  have hi : Function.Injective q := hM (commutator K) q hq hcentral
  obtain ⟨x, hx⟩ := hq u
  refine ⟨x, congrArg Subtype.val hx, ?_⟩
  calc
    orderOf (((x : K) : N)) = orderOf (x : K) :=
      orderOf_injective K.subtype Subtype.val_injective (x : K)
    _ = orderOf x := orderOf_injective (commutator K).subtype Subtype.val_injective x
    _ = orderOf (q x) := (orderOf_injective q hi x).symm
    _ = orderOf u := congrArg orderOf hx

theorem original_fixed_from_derived_element
    (gamma : MulAut N) (hgamma2 : gamma ^ 2 = 1)
    (hindex : (innerAutomorphisms (N ⧸ Subgroup.center N)).index = 2)
    (houter : CenterQuotientAutomorphisms.automorphismHom
      (QuotientGroup.mk' (Subgroup.center N)) (QuotientGroup.mk'_surjective _)
      (QuotientGroup.ker_mk' _) gamma ∉ innerAutomorphisms (N ⧸ Subgroup.center N))
    (z : Subgroup.center N) (hz : ∀ c : Subgroup.center N, c ∈ Subgroup.zpowers z)
    (hzorder : orderOf z = 2)
    (U : Subgroup (N ⧸ Subgroup.center N)) [Group.IsPerfect U]
    (hM : FixedCoverDerivedR36.TrivialMultiplierInput U)
    (hgamma : ∀ g : N, QuotientGroup.mk' (Subgroup.center N) g ∈ U →
      QuotientGroup.mk' (Subgroup.center N) (gamma g) = QuotientGroup.mk' (Subgroup.center N) g)
    (x : commutator (U.comap (QuotientGroup.mk' (Subgroup.center N))))
    {n : ℕ} (hn : 0 < n)
    (horder : orderOf (((x : U.comap (QuotientGroup.mk' (Subgroup.center N))) : N)) = n)
    (zeta : ℂˣ) (hzeta : IsPrimitiveRoot (zeta : ℂ) n)
    (rho : OrdinaryIrreducibleCharacter N) (hfaithful : Function.Injective rho.representation)
    (hfixed : ∀ g : N, rho.character (gamma g) = rho.character g)
    (X : OrdinaryIrreducibleCharacter (Ambient gamma))
    (hext : ∀ g : N, X.character (SemidirectProduct.inl g) = rho.character g)
    (hXfield : X.field ≤ cyclotomicField n) (hB : BrauerRealisationInput (Ambient gamma)) :
    let xN : N := (x : U.comap (QuotientGroup.mk' (Subgroup.center N)))
    let L := Subgroup.center N ⊔ Subgroup.zpowers xN
    let H := L.map (SemidirectProduct.inl : N →* Ambient gamma) ⊔
      (SemidirectProduct.inr : Subgroup.zpowers gamma →* Ambient gamma).range
    ∃ P : CyclotomicMatchedPairRealization N rho rho.automorphismStabilizer,
      P.ambient = Ambient gamma ∧ HEq P.lower H ∧
      P.pair.lowerDimension = 1 ∧ P.pair.alpha.degree = 1 ∧
      P.pair.alpha.field = cyclotomicField n ∧
      ∃ e : P.ambient ≃* Ambient gamma,
        (∀ t : P.normal, e (t : P.ambient) =
          SemidirectProduct.inl (P.normalEquiv t)) ∧
        P.lower.map e.toMonoidHom = H ∧
        ∀ g : P.ambient, (P.pair.upper.character g : ℂ) = X.character (e g) := by
  classical
  let phi := (Subgroup.zpowers gamma).subtype
  let ga := generatorAut gamma
  have hgen (a : Subgroup.zpowers gamma) : a ∈ Subgroup.zpowers ga := by
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp a.property
    exact Subgroup.mem_zpowers_iff.mpr ⟨j, Subtype.ext hj⟩
  have hga2 : ga ^ 2 = 1 := Subtype.ext hgamma2
  have houterN : gamma ∉ (MulAut.conj : N →* MulAut N).range := by
    rintro ⟨v, hv⟩
    apply houter
    refine ⟨QuotientGroup.mk' (Subgroup.center N) v, ?_⟩
    ext q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center N) q
    rw [← hv, CenterQuotientAutomorphisms.automorphismHom_projection]
    simp only [MulAut.conj_apply, map_mul, map_inv]
  let xN : N := (x : U.comap (QuotientGroup.mk' (Subgroup.center N)))
  let L := Subgroup.center N ⊔ Subgroup.zpowers xN
  let H := L.map (SemidirectProduct.inl : N →* Ambient gamma) ⊔
    (SemidirectProduct.inr : Subgroup.zpowers gamma →* Ambient gamma).range
  obtain ⟨hL, hH, eL, heL, e, he, theta, Y, hthetaZ, hthetax, hY, hYga,
      hthetafield, hYfield, hYfixed⟩ :=
    FixedCoverCarrierOriginalR36.original_carrier phi ga hgen hga2
      z hz hzorder U hM hgamma x hn horder zeta hzeta
  let jH : H →* L := (MonoidHom.fst L (Subgroup.zpowers gamma)).comp e.symm.toMonoidHom
  have hleft (h : H) : (jH h : N) = (h : Ambient gamma).left := by
    have hh := he (e.symm h)
    rw [e.apply_symm_apply] at hh
    exact (congrArg SemidirectProduct.left hh).symm
  have hYall (h : H) : Y h = theta (jH h) := by
    change Y h = theta (e.symm h).1
    simpa only [e.apply_symm_apply] using hY (e.symm h).1 (e.symm h).2
  let j : (normal gamma ⊓ H : Subgroup (Ambient gamma)) →* L :=
    jH.comp (Subgroup.inclusion inf_le_right)
  have hj : Function.Surjective j := by
    intro l
    have hnrm : (e (l, 1) : Ambient gamma) ∈ normal gamma := by
      rw [he]
      rfl
    refine ⟨⟨e (l, 1), hnrm, (e (l, 1)).property⟩, ?_⟩
    change (e.symm (e (l, 1))).1 = l
    rw [e.symm_apply_apply]
  let alpha := OrdinaryIrreducibleCharacter.ofLinearCharacter (theta.comp j)
  have halpha : alpha.field = cyclotomicField n := by
    change characterField alpha.character = _
    have ha : alpha.character = (fun l => (theta l : ℂ)) ∘ j :=
      funext (OrdinaryIrreducibleCharacter.ofLinearCharacter_character _)
    rw [ha, characterField_comp_eq_of_surjective _ _ hj]
    exact hthetafield
  have hnormal : normal gamma =
      (SemidirectProduct.inl : N →* Ambient gamma).range :=
    SemidirectProduct.range_inl_eq_ker_rightHom.symm
  have hYz : Y ⟨SemidirectProduct.inl (z : N),
      Subgroup.mem_sup_left ⟨z, (show Subgroup.center N ≤ L from le_sup_left) z.property, rfl⟩⟩ = -1 := by
    have hez := he (⟨z, (show Subgroup.center N ≤ L from le_sup_left) z.property⟩, 1)
    have hEq : e (⟨z, (show Subgroup.center N ≤ L from le_sup_left) z.property⟩, 1) =
        ⟨SemidirectProduct.inl (z : N), Subgroup.mem_sup_left
          ⟨z, (show Subgroup.center N ≤ L from le_sup_left) z.property, rfl⟩⟩ := Subtype.ext hez
    rw [← hEq, hY]
    exact hthetaZ
  obtain ⟨hC, hs⟩ := FixedCoverCarrierScalarR36.normalized_scalar
    phi ga hgen hga2 houterN z hz hzorder L le_sup_left Y hYz rho hfaithful X hext
  rw [← hnormal] at hC hs
  have hproper : L < ⊤ := CyclicCentreInnerMatchedPairR12.carrier_proper xN
    (Group.IsPerfect.not_isMulCommutative (G := N))
  let geo : MatchedPairGeometry (normal gamma) H := {
    normal := inferInstance
    centralizer_le := hC
    factor := fun g => ⟨normalEquiv gamma g.left,
      ⟨SemidirectProduct.inr g.right, Subgroup.mem_sup_right ⟨g.right, rfl⟩⟩, by
        apply SemidirectProduct.ext <;> simp⟩
    lower_proper := by
      apply lt_iff_le_and_ne.mpr
      refine ⟨inf_le_left, ?_⟩
      intro heq
      have htop : (⊤ : Subgroup N) ≤ L := by
        intro v _
        have hv : (normalEquiv gamma v : Ambient gamma) ∈ H := by
          have hmem : (normalEquiv gamma v : Ambient gamma) ∈ normal gamma ⊓ H :=
            by rw [heq]; exact (normalEquiv gamma v).property
          exact hmem.2
        have hl := (jH ⟨normalEquiv gamma v, hv⟩).property
        rwa [hleft] at hl
      exact (ne_of_lt hproper) (top_unique htop) }
  let rhoN := rho.pullbackOfEquiv (normalEquiv gamma).symm
  have hXnormal (t : normal gamma) : X.character t.val = rhoN.character t := by
    obtain ⟨v, rfl⟩ := (normalEquiv gamma).surjective t
    change X.character (SemidirectProduct.inl v) =
      rho.character ((normalEquiv gamma).symm (normalEquiv gamma v))
    rw [MulEquiv.symm_apply_apply]
    exact hext v
  obtain ⟨P, hPa, hPd, hPX, hPY⟩ := same_line_matched (normal gamma) H rhoN X hXnormal
    Y alpha
    (fun m => (congrArg (fun a : ℂˣ => (a : ℂ)) (hYall ⟨m.val, m.property.2⟩)).trans
      (OrdinaryIrreducibleCharacter.ofLinearCharacter_character (theta.comp j) m).symm)
    geo (fun c => by simpa only [X.character_one,
      Irr.coe_ofOrdinary, OrdinaryIrreducibleCharacter.ofLinearCharacter_character,
      map_one, Units.val_one, div_one] using hs ⟨c.val, hC c.property⟩ c.property)
    (by rw [halpha]; exact hXfield)
    (fun sigma hfix => hYfixed sigma (by rwa [halpha] at hfix)) hB
  have himage : (conjugationImage (normal gamma)).map
      (MulAut.congr (normalEquiv gamma).symm).toMonoidHom = ⊤ := by
    apply top_unique
    intro a _
    rcases DoubleCoverAutomorphismCasesR36.automorphism_cases
        (QuotientGroup.mk' (Subgroup.center N)) (QuotientGroup.mk'_surjective _)
        (QuotientGroup.ker_mk' _) hindex gamma houter a with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · refine ⟨conjugationAction (normal gamma) (SemidirectProduct.inl v),
        ⟨SemidirectProduct.inl v, rfl⟩, ?_⟩
      ext t
      change (normalEquiv gamma).symm
        (conjugationAction (normal gamma) (SemidirectProduct.inl v)
          (normalEquiv gamma t)) = v * t * v⁻¹
      simpa only [SemidirectProduct.left_inl, SemidirectProduct.right_inl,
        OneMemClass.coe_one, MulAut.one_apply, MulAut.conj_apply] using
        normalEquiv_conjugation gamma (SemidirectProduct.inl v) t
    · refine ⟨conjugationAction (normal gamma) ⟨v, ga⟩, ⟨⟨v, ga⟩, rfl⟩, ?_⟩
      ext t
      change (normalEquiv gamma).symm
        (conjugationAction (normal gamma) ⟨v, ga⟩
          (normalEquiv gamma t)) = v * (ga.val t) * v⁻¹
      simpa only [MulAut.mul_apply, MulAut.conj_apply] using
        normalEquiv_conjugation gamma ⟨v, ga⟩ t
  have hstab := DoubleCoverAutomorphismCasesR36.stabilizer_of_fixed
    (QuotientGroup.mk' (Subgroup.center N)) (QuotientGroup.mk'_surjective _)
    (QuotientGroup.ker_mk' _) hindex gamma houter rho hfixed
  let D : CyclotomicMatchedPairRealization N rho rho.automorphismStabilizer := {
    ambient := Ambient gamma
    normal := normal gamma
    lower := H
    normalEquiv := (normalEquiv gamma).symm
    actionGroup := conjugationImage (normal gamma)
    pair := P
    action_image := himage.trans hstab.symm }
  refine ⟨D, rfl, HEq.rfl, hPd, ?_, ?_, MulEquiv.refl _, ?_, ?_, hPX⟩
  · rw [hPa]
    rfl
  · exact congrArg OrdinaryIrreducibleCharacter.field hPa |>.trans halpha
  · intro t
    exact (congrArg Subtype.val ((normalEquiv gamma).apply_symm_apply t)).symm
  · change H.map (MonoidHom.id (Ambient gamma)) = H
    exact H.map_id

end Feit.CoverTwoG24FixedOriginalR37
