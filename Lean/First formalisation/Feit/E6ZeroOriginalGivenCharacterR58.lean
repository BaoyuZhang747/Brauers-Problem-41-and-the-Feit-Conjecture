import Feit.E6ZeroOriginalOrientedRestrictionR58

/-! The prescribed original character is selected through the compatible
Step3 regular-embedding Jordan construction. Constituency and its actual
component orbit are the precise GM2.6.16/21/22 input; no trace identity is an
input. The same source152 family and quotient line give equality on M, and
the passed norm-one restriction forces the given constituent to be that
restriction. The actual Q-to-M image equivalence and projection square are
group maps, not character conclusions. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOriginalGivenCharacterR58
open E6ZeroCyclicLabelsR53

variable {T : Type} [Group T] [Finite T] {U : Type*} [Group U] [Finite U]
  (M : Subgroup T) [M.Normal] [IsMulCommutative (T ⧸ M)]
  (E : Set (Irr T)) (family : Triple 3 → Irr T)
  (hfamily : ∀ i, family i ∈ E) (unipotent : Triple 3 → Irr U)
  (D : E6ZeroOrientedClassicalRestrictionR58.Source M E family hfamily unipotent)

/-- The actual component orbit has a single restricted character on M.
This is derived from the quotient-line action, without a trace premise. -/
theorem component_orbit_restriction (i : Triple 3) (theta : E) (c : D.component)
    (horbit : D.chosen theta = D.componentAction c (D.chosen ⟨family i, hfamily i⟩)) :
    ∀ m : M, theta.val m = family i m := by
  have heq := D.chosen.injective
    (horbit.trans (D.component_equivariance c ⟨family i, hfamily i⟩).symm)
  intro m
  have hv := congrArg (fun z : E => z.val (m : T)) heq
  have hm : QuotientGroup.mk' M (m : T) = 1 :=
    (QuotientGroup.eq_one_iff (m : T)).mpr m.property
  simpa only [Irr.twist_apply, MonoidHom.comp_apply, hm, map_one,
    Units.val_one, one_mul] using hv

/-- For the GIVEN original cover character, the compatible Step3 constituent
and component-orbit label imply the literal trace of the SAME selected rho.
Only the actual group-map square is supplied. -/
theorem prescribed_cover_trace
    (hinjective : Function.Injective unipotent)
    (i : Triple 3) (horiented : i = (0,1,2) ∨ i = (0,2,1))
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
  have htheta := component_orbit_restriction M E family hfamily unipotent D i theta c horbit
  have hirred := E6ZeroOriginalOrientedRestrictionR58.original_restriction_irreducible
    M E family hfamily unipotent D hinjective (MonoidHom.id T) M
    (by simp) i horiented (family i).realization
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

end Feit.E6ZeroOriginalGivenCharacterR58
