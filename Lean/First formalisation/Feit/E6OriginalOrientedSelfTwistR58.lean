import Feit.E6ZeroOrientedClassicalRestrictionR58

/-! The two original oriented 012/021 characters have no nontrivial quotient
line self twist. The actual registered whole-series/component dictionary is
the SAME Source used for the classical restriction theorem. Its component
code and factor action, together with injective original labels, determine
the line. We compare with the trivial line, without imposing a group law or
an identity normalization on the component code. Restriction irreducibility,
descent to the simple image, and the GIVEN original character are separate.
-/
noncomputable section
set_option Elab.async false

namespace Feit.E6OriginalOrientedSelfTwistR58
open E6ZeroCyclicLabelsR53 E6ZeroOrientedClassicalRestrictionR58

variable {T U : Type*} [Group T] [Finite T] [Group U] [Finite U]
  (M : Subgroup T) [M.Normal] (E : Set (Irr T))
  (family : Triple 3 → Irr T) (hfamily : ∀ i, family i ∈ E)
  (unipotent : Triple 3 → Irr U)
  (D : Source M E family hfamily unipotent)
  (hinjective : Function.Injective unipotent)

include hinjective in
private theorem self_twist_component_code (i : Triple 3)
    (horiented : i = (0,1,2) ∨ i = (0,2,1))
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
    rcases horiented with rfl | rfl <;> decide
  exact ⟨c, hc, hfree (D.componentCode c) hi.symm⟩

include D hinjective in
/-- On either SAME original orientation, a quotient line fixing the character
is the trivial line. No restriction irreducibility or self-twist outcome is
assumed in the source dictionary. -/
theorem oriented_self_twist_trivial (i : Triple 3)
    (horiented : i = (0,1,2) ∨ i = (0,2,1))
    (ell : T ⧸ M →* ℂˣ)
    (hfix : (family i).twist (ell.comp (QuotientGroup.mk' M)) = family i) :
    ell = 1 := by
  obtain ⟨c, hc, hcode⟩ := self_twist_component_code M E family hfamily unipotent
    D hinjective i horiented ell hfix
  have hline : (1 : T ⧸ M →* ℂˣ).comp (QuotientGroup.mk' M) = 1 := by
    ext t
    rfl
  have hone : (family i).twist
      ((1 : T ⧸ M →* ℂˣ).comp (QuotientGroup.mk' M)) = family i := by
    rw [hline]
    exact Irr.twist_one (family i)
  obtain ⟨cOne, hcOne, hcodeOne⟩ := self_twist_component_code M E family hfamily
    unipotent D hinjective i horiented 1 hone
  have hcEq : c = cOne := D.componentCode.injective (hcode.trans hcodeOne.symm)
  exact hc.symm.trans ((congrArg (fun a => (D.componentLine a).val) hcEq).trans hcOne)

end Feit.E6OriginalOrientedSelfTwistR58
