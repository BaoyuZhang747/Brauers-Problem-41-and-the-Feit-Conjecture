import Feit.E6ZeroOriginalGivenCharacterR58
import Feit.E6ZeroOrientedFullActorR57

/-! The original repeated nonconstant A2-cubed characters. The SAME component
and canonical-family dictionary gives freeness, irreducible restriction and the
GIVEN cover trace. Flip lies in the same component orbit, so the actual simple
restriction is real; its cubic upper bound then gives rationality. The original
field and graph value laws yield fixation on the SAME simple image. The
canonical upstairs extension is never assumed real. Selection of the unique
real extension and its translated neutral series belong to the final caller.
No constant-label or other-centralizer application is asserted here. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators IsMulCommutative
namespace Feit.E6ZeroOriginalRepeatedCharacterR59
open E6ZeroCyclicLabelsR53 E6ZeroOrientedClassicalRestrictionR58

variable {T : Type} [Group T] [Finite T] {U : Type*} [Group U] [Finite U]
  (M : Subgroup T) [M.Normal] [IsMulCommutative (T ⧸ M)]
  (E : Set (Irr T)) (family : Triple 3 → Irr T)
  (hfamily : ∀ i, family i ∈ E) (unipotent : Triple 3 → Irr U)
  (D : E6ZeroOrientedClassicalRestrictionR58.Source M E family hfamily unipotent)
  (hinjective : Function.Injective unipotent)


include hinjective in
private theorem self_twist_component_code (i : Triple 3)
    (hmoved : ¬ Fixed i)
    (ell : T ⧸ M →* ℂˣ)
    (hfix : (family i).twist (ell.comp (QuotientGroup.mk' M)) = family i) :
    ∃ c : D.component, (D.componentLine c).val = ell ∧ D.componentCode c = 0 := by
  classical
  have hshift : D.translate ell D.base = D.base := by
    apply D.disjoint _ _ (family i)
    · rw [← hfix]
      apply (D.translation ell D.base (family i)).mp
      rw [D.base_eq]
      exact hfamily i
    · rw [D.base_eq]
      exact hfamily i
  have hstabilizes : ∀ theta : Irr T, theta ∈ E ↔
      theta.twist (ell.comp (QuotientGroup.mk' M)) ∈ E := by
    intro theta
    simpa only [hshift, D.base_eq] using D.translation ell D.base theta
  let c := D.componentLine.symm ⟨ell, hstabilizes⟩
  have hc : (D.componentLine c).val = ell :=
    congrArg Subtype.val (D.componentLine.apply_symm_apply ⟨ell, hstabilizes⟩)
  have hlabel (k : Triple 3) :
      (D.chosen ⟨family k, hfamily k⟩).val = unipotent k :=
    (congrArg Subtype.val
      (same_parameter_comparison M E family hfamily unipotent D _)).trans
      (D.canonical_label k)
  have heq : (⟨(family i).twist ((D.componentLine c).val.comp (QuotientGroup.mk' M)),
      ((D.componentLine c).property (family i)).mp (hfamily i)⟩ : E) =
      ⟨family i, hfamily i⟩ := by
    apply Subtype.ext
    simpa only [hc] using hfix
  have hcomp := D.component_equivariance c ⟨family i, hfamily i⟩
  rw [heq] at hcomp
  have hi : i = (rot^[((D.componentCode c).val)]) i := hinjective
    ((hlabel i).symm.trans ((congrArg Subtype.val hcomp).trans
      (D.factor_action c i (D.chosen ⟨family i, hfamily i⟩) (hlabel i))))
  have hfree : ∀ k : Fin 3, (rot^[k.val]) i = i → k = 0 := by
    have h : ∀ j : Triple 3, ¬ Fixed j →
        ∀ k : Fin 3, (rot^[k.val]) j = j → k = 0 := by decide
    exact h i hmoved
  exact ⟨c, hc, hfree (D.componentCode c) hi.symm⟩

include D hinjective in
/-- A quotient line fixing a SAME nonconstant original label is trivial. -/
private theorem free_self_twist_trivial (i : Triple 3)
    (hmoved : ¬ Fixed i)
    (ell : T ⧸ M →* ℂˣ)
    (hfix : (family i).twist (ell.comp (QuotientGroup.mk' M)) = family i) :
    ell = 1 := by
  obtain ⟨c, hc, hcode⟩ := self_twist_component_code M E family hfamily unipotent
    D hinjective i hmoved ell hfix
  have hline : (1 : T ⧸ M →* ℂˣ).comp (QuotientGroup.mk' M) = 1 := by
    ext t
    rfl
  have hone : (family i).twist
      ((1 : T ⧸ M →* ℂˣ).comp (QuotientGroup.mk' M)) = family i := by
    rw [hline]
    exact Irr.twist_one (family i)
  obtain ⟨cOne, hcOne, hcodeOne⟩ := self_twist_component_code M E family hfamily
    unipotent D hinjective i hmoved 1 hone
  have hcEq : c = cOne := D.componentCode.injective (hcode.trans hcodeOne.symm)
  exact hc.symm.trans ((congrArg (fun a => (D.componentLine a).val) hcEq).trans hcOne)


include D hinjective in
/-- The literal restriction norm for a nonconstant original label. -/
private theorem restriction_norm_one (i : Triple 3)
    (hmoved : ¬ Fixed i) :
    characterInnerProduct ((family i : T → ℂ) ∘ M.subtype)
      ((family i : T → ℂ) ∘ M.subtype) = 1 := by
  classical
  letI : Fintype T := Fintype.ofFinite T
  letI : Fintype (T ⧸ M →* ℂˣ) := Fintype.ofFinite _
  rw [← OrdinaryAbelianQuotientTwistSumR12.sum_quotient_twist_pairing M]
  have hv (ell : T ⧸ M →* ℂˣ) :
      (fun g => (ell (QuotientGroup.mk' M g) : ℂ) * family i g) =
        ((family i).twist (ell.comp (QuotientGroup.mk' M)) : T → ℂ) := by
    funext g
    simp only [Irr.twist_apply, MonoidHom.comp_apply, mul_comm]
  simp_rw [hv, OrdinaryFiniteCharacterExpansionR6.irreducible_pairing]
  rw [Finset.sum_eq_single (1 : T ⧸ M →* ℂˣ)]
  · simp
  · intro ell _ hne
    have hn : (family i).twist (ell.comp (QuotientGroup.mk' M)) ≠ family i := by
      intro hfix
      exact hne (free_self_twist_trivial
        M E family hfamily unipotent D hinjective i hmoved ell hfix)
    simp [Ne.symm hn]
  · simp


variable {N : Type*} [Group N] [Finite N]
  (pi : T →* N) (S : Subgroup N) (himage : S = M.map pi)

include D hinjective himage in
/-- Irreducibility of the SAME rho matrices on the actual simple image.
This result is independent of any chosen irreducible cover character. -/
theorem free_restriction_irreducible (i : Triple 3)
    (hmoved : ¬ Fixed i)
    (rho : OrdinaryIrreducibleCharacter N)
    (hinflate : ∀ t, family i t = rho.character (pi t)) :
    Representation.IsIrreducible (rho.representation.comp S.subtype) := by
  classical
  let q : M →* S :=
    { toFun := fun m => ⟨pi m, by
        rw [himage]
        exact Subgroup.mem_map.mpr ⟨m, m.property, rfl⟩⟩
      map_one' := by
        apply Subtype.ext
        exact pi.map_one
      map_mul' := by
        intro x y
        apply Subtype.ext
        exact pi.map_mul x y }
  have hq : Function.Surjective q := by
    intro s
    have hs : (s : N) ∈ M.map pi := by
      rw [← himage]
      exact s.property
    obtain ⟨t, ht, hpi⟩ := Subgroup.mem_map.mp hs
    refine ⟨⟨t, ht⟩, ?_⟩
    apply Subtype.ext
    exact hpi
  letI : Nonempty (Fin rho.dimension) := ⟨⟨0, rho.degree_pos⟩⟩
  let R : Representation ℂ S (Fin rho.dimension → ℂ) :=
    rho.representation.comp S.subtype
  let RM : Representation ℂ M (Fin rho.dimension → ℂ) := R.comp q
  have hRM : RM.character = (family i : T → ℂ) ∘ M.subtype := by
    funext m
    change rho.character (pi m) = family i m
    exact (hinflate m).symm
  have hnorm : characterInnerProduct RM.character RM.character = 1 := by
    rw [hRM]
    exact restriction_norm_one M E family hfamily unipotent D hinjective i hmoved
  have hdim : Module.finrank ℂ (Representation.IntertwiningMap RM RM) = 1 := by
    rw [characterInnerProduct_eq_finrank] at hnorm
    exact_mod_cast hnorm
  have hIrred : Representation.IsIrreducible RM :=
    irreducible_of_finrank_intertwining_self_eq_one RM hdim
  exact (isIrreducible_comp_iff_of_surjective R q hq).mp hIrred


/-- For the GIVEN original cover character, the compatible Step3 constituent
and component-orbit label imply the literal trace of the SAME selected rho.
Only the actual group-map square is supplied. -/
private theorem prescribed_cover_trace
    (hinjective : Function.Injective unipotent)
    (i : Triple 3) (hmoved : ¬ Fixed i)
    {N Q : Type*} [Group N] [Group Q]
    (pi : T →* N) (S : Subgroup N) (piQ : Q →* S)
    (eQM : Q ≃* M)
    (hmap : ∀ q, pi (eQM q : T) = ((piQ q : S) : N))
    (rho : OrdinaryIrreducibleCharacter N)
    (hinflate : ∀ t, family i t = rho.character (pi t))
    (chiQ : OrdinaryIrreducibleCharacter Q)
    (hselector : ∃ theta : E, ∃ c : D.component,
      Irr.LiesAbove M.subtype
        (Irr.ofOrdinary (chiQ.pullback eQM.symm.toMonoidHom eQM.symm.surjective)) theta.val ∧
      D.chosen theta = D.componentAction c (D.chosen ⟨family i, hfamily i⟩)) :
    ∀ q, chiQ.character q = rho.character ((piQ q : S) : N) := by
  classical
  let chiM : Irr M :=
    Irr.ofOrdinary (chiQ.pullback eQM.symm.toMonoidHom eQM.symm.surjective)
  obtain ⟨theta, c, hconstituent, horbit⟩ := hselector
  have htheta := E6ZeroOriginalGivenCharacterR58.component_orbit_restriction M E family hfamily unipotent D i theta c horbit
  have hirred := free_restriction_irreducible
    M E family hfamily unipotent D hinjective (MonoidHom.id T) M
    (by simp) i hmoved (family i).realization
    (fun t => (congrFun (family i).realization_character t).symm)
  let restricted : OrdinaryIrreducibleCharacter M :=
    ⟨(family i).realization.dimension, (family i).realization.representation.comp M.subtype,
      hirred⟩
  let chiR : Irr M := Irr.ofOrdinary restricted
  have hr (m : M) : chiR m = family i m := by
    change (family i).realization.character (m : T) = family i m
    exact congrFun (family i).realization_character m
  have hfun : (theta.val : T → ℂ) ∘ M.subtype = (chiR : M → ℂ) :=
    funext (fun m => (htheta m).trans (hr m).symm)
  have hpair : characterInnerProduct (chiM : M → ℂ) (chiR : M → ℂ) ≠ 0 := by
    change characterInnerProduct (chiM : M → ℂ)
      ((theta.val : T → ℂ) ∘ M.subtype) ≠ 0 at hconstituent
    rw [hfun] at hconstituent
    exact hconstituent
  have heq : chiR = chiM := by
    by_contra hne
    apply hpair
    rw [OrdinaryFiniteCharacterExpansionR6.irreducible_pairing]
    simp only [hne, if_false]
  intro q
  have hm : chiM (eQM q) = chiQ.character q := by
    change chiQ.character (eQM.symm (eQM q)) = chiQ.character q
    rw [eQM.symm_apply_apply]
  have hv := congrArg (fun chi : Irr M => chi (eQM q)) heq
  exact hm.symm.trans (hv.symm.trans ((hr (eQM q)).trans
    ((hinflate (eQM q)).trans (congrArg rho.character (hmap q)))))


private theorem field_bot_of_cubic_real {A : Type*} (chi : A → ℂ)
    (hupper : characterField chi ≤ cyclotomicField 3)
    (hreal : ∀ a, star (chi a) = chi a) : characterField chi = ⊥ := by
  by_contra hnotBot
  letI : FiniteDimensional ℚ (characterField chi) := FiniteDimensional.of_injective
    (IntermediateField.inclusion hupper).toLinearMap
    (IntermediateField.inclusion hupper).injective
  have hpos : 0 < Module.finrank ℚ (characterField chi) := Module.finrank_pos
  have hneOne : Module.finrank ℚ (characterField chi) ≠ 1 := by
    intro h
    exact hnotBot (IntermediateField.finrank_eq_one_iff.mp h)
  have hdegree : Module.finrank ℚ (cyclotomicField 3) = 2 := by
    rw [cyclotomicField_finrank]
    decide
  have heq : characterField chi = cyclotomicField 3 := by
    apply IntermediateField.eq_of_le_of_finrank_le hupper
    change Module.finrank ℚ (cyclotomicField 3) ≤ Module.finrank ℚ (characterField chi)
    omega
  exact E6ZeroOrientedFullActorR57.cubic_not_real chi heq hreal

include D in
private theorem repeated_flip_restriction (i : Triple 3) (hrepeated : Repeated i) :
    ∀ m : M, family (flip i) m = family i m := by
  have hfinite : ∀ j : Triple 3, Repeated j →
      ∃ k : Fin 3, flip j = (rot^[k.val]) j := by decide
  obtain ⟨k, hk⟩ := hfinite i hrepeated
  let c := D.componentCode.symm k
  have hc : D.componentCode c = k := D.componentCode.apply_symm_apply k
  have hlabel (j : Triple 3) :
      (D.chosen ⟨family j, hfamily j⟩).val = unipotent j :=
    (congrArg Subtype.val (same_parameter_comparison M E family hfamily unipotent D _)).trans
      (D.canonical_label j)
  have horbit : D.chosen ⟨family (flip i), hfamily (flip i)⟩ =
      D.componentAction c (D.chosen ⟨family i, hfamily i⟩) := by
    apply Subtype.ext
    calc
      (D.chosen ⟨family (flip i), hfamily (flip i)⟩).val = unipotent (flip i) := hlabel _
      _ = unipotent ((rot^[((D.componentCode c).val)]) i) := by
        rw [hc]
        exact congrArg unipotent hk
      _ = (D.componentAction c (D.chosen ⟨family i, hfamily i⟩)).val :=
        (D.factor_action c i _ (hlabel i)).symm
  exact E6ZeroOriginalGivenCharacterR58.component_orbit_restriction
    M E family hfamily unipotent D i ⟨family (flip i), hfamily (flip i)⟩ c horbit

include D hinjective in
/-- SAME prescribed cover trace, rational field, and both actual generator
fixations on the simple image. Canonical coefficient/actor equations are
supplied by the retained JordanInputs at these same objects; the desired
restriction field, trace and fixation are deductions. -/
theorem prescribed_repeated_inputs
    (i : Triple 3) (hrepeated : Repeated i) (hmoved : ¬ Fixed i)
    {N Q : Type*} [Group N] [Group Q]
    (pi : T →* N) (S : Subgroup N) (himage : S = M.map pi)
    (piQ : Q →* S) (eQM : Q ≃* M)
    (hmap : ∀ q, pi (eQM q : T) = ((piQ q : S) : N))
    (rho : OrdinaryIrreducibleCharacter N)
    (hinflate : ∀ t, family i t = rho.character (pi t))
    (chiQ : OrdinaryIrreducibleCharacter Q)
    (hselector : ∃ theta : E, ∃ c : D.component,
      Irr.LiesAbove M.subtype
        (Irr.ofOrdinary (chiQ.pullback eQM.symm.toMonoidHom eQM.symm.surjective)) theta.val ∧
      D.chosen theta = D.componentAction c (D.chosen ⟨family i, hfamily i⟩))
    (hupper : (family i).field ≤ cyclotomicField 3)
    (hconjugate : ∀ t, star (family i t) = family (flip i) t)
    (phi gamma : MulAut T) (phiN gammaN : MulAut N)
    (hphi : ∀ t, pi (phi t) = phiN (pi t))
    (hgamma : ∀ t, pi (gamma t) = gammaN (pi t))
    (hfieldValue : (∀ t, family i (phi t) = family i t) ∨
      (∀ t, family i (phi t) = family (flip i) t))
    (hgraphValue : ∀ t, family i (gamma t) = family (flip i) t) :
    (∀ q, chiQ.character q = rho.character ((piQ q : S) : N)) ∧
      chiQ.field = ⊥ ∧
      (∀ s : S, rho.character (phiN (s : N)) = rho.character (s : N)) ∧
      (∀ s : S, rho.character (gammaN (s : N)) = rho.character (s : N)) := by
  have htrace := prescribed_cover_trace M E family hfamily unipotent D
    hinjective i hmoved pi S piQ eQM hmap rho hinflate chiQ hselector
  have hflip := repeated_flip_restriction M E family hfamily unipotent D i hrepeated
  have hQ (q : Q) : chiQ.character q = family i (eQM q : T) :=
    (htrace q).trans ((congrArg rho.character (hmap q)).symm.trans (hinflate (eQM q)).symm)
  have hrealQ (q : Q) : star (chiQ.character q) = chiQ.character q := by
    rw [hQ, hconjugate]
    exact hflip (eQM q)
  have hupperQ : characterField chiQ.character ≤ cyclotomicField 3 := by
    rw [show chiQ.character = (family i : T → ℂ) ∘ (fun q : Q => (eQM q : T))
      from funext hQ]
    exact (characterField_comp_le _ _).trans hupper
  have hbot : chiQ.field = ⊥ := field_bot_of_cubic_real chiQ.character hupperQ hrealQ
  have hfixed (a : MulAut T) (aN : MulAut N)
      (hnatural : ∀ t, pi (a t) = aN (pi t))
      (hvalues : ∀ m : M, family i (a m) = family i m) :
      ∀ s : S, rho.character (aN (s : N)) = rho.character (s : N) := by
    intro s
    have hs : (s : N) ∈ M.map pi := by
      rw [← himage]
      exact s.property
    obtain ⟨m, hm, hms⟩ := Subgroup.mem_map.mp hs
    calc
      rho.character (aN (s : N)) = rho.character (aN (pi m)) :=
        (congrArg (fun x => rho.character (aN x)) hms).symm
      _ = rho.character (pi (a m)) := (congrArg rho.character (hnatural m)).symm
      _ = family i (a m) := (hinflate (a m)).symm
      _ = family i m := hvalues ⟨m, hm⟩
      _ = rho.character (pi m) := hinflate m
      _ = rho.character (s : N) := congrArg rho.character hms
  refine ⟨htrace, hbot, hfixed phi phiN hphi ?_, hfixed gamma gammaN hgamma ?_⟩
  · intro m
    rcases hfieldValue with hfieldValue | hfieldValue
    · exact hfieldValue m
    · exact (hfieldValue m).trans (hflip m)
  · intro m
    exact (hgraphValue m).trans (hflip m)

end Feit.E6ZeroOriginalRepeatedCharacterR59
