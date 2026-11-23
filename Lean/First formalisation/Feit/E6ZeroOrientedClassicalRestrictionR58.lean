import Feit.E6ZeroOrientedJordanInputsR57
import Feit.CyclicExtensionTorsor
import Feit.Conductor

/-! The two original oriented simple restrictions, using one actual classical
centralizer. GM2.6.21 supplies a chosen whole-series bijection; the actual common
Deligne--Lusztig coefficient formula and GM4.4.23 compare it with the canonical
bijection at this ONE parameter. Its actual component action then combines with
the literal quotient-line torsor to separate the two simple restrictions.
The original regular embedding, rational-series partition, all-torus indexing,
component/Theta identification and type-A factor action remain precise source
interpretations. No equality of Jordan families or simple-orbit injectivity is
supplied, and no new normalizer-lift construction is used. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrientedClassicalRestrictionR58
open scoped BigOperators
open E6ZeroCyclicLabelsR53

/-- The actual ordinary scalar product against a displayed DL class function. -/
def coefficient {H : Type*} [Group H] [Finite H]
    (chi : Irr H) (R : H → ℂ) : ℂ :=
  letI : Fintype H := Fintype.ofFinite H
  (Nat.card H : ℂ)⁻¹ * ∑ h : H, chi h * star (R h)

/-- Literal series-stabilizing quotient lines; no separate membership oracle. -/
def SeriesLines {T : Type*} [Group T] (M : Subgroup T) [M.Normal]
    (E : Set (Irr T)) :=
  {ell : T ⧸ M →* ℂˣ // ∀ theta : Irr T,
    theta ∈ E ↔ theta.twist (ell.comp (QuotientGroup.mk' M)) ∈ E}

/-- These are the actual whole-series/centralizer dictionaries, not a chosen
simple-character parametrization. `componentLine` is the underlying equivalence
of GM2.6.20. `factor_action` is the same central-isogeny/product dictionary and
actual cyclic permutation of the three A2 factors. -/
structure Source {T U : Type*} [Group T] [Finite T] [Group U] [Finite U]
    (M : Subgroup T) [M.Normal] (E : Set (Irr T))
    (family : Triple 3 → Irr T) (hfamily : ∀ i, family i ∈ E)
    (unipotent : Triple 3 → Irr U) where
  labels : Type
  allSeries : labels → Set (Irr T)
  base : labels
  base_eq : allSeries base = E
  disjoint : ∀ l l' theta, theta ∈ allSeries l → theta ∈ allSeries l' → l = l'
  translate : (T ⧸ M →* ℂˣ) → Equiv.Perm labels
  translation : ∀ ell l theta, theta ∈ allSeries l ↔
    theta.twist (ell.comp (QuotientGroup.mk' M)) ∈ allSeries (translate ell l)
  unipotents : Set (Irr U)
  tori : Type
  upstairsDL : tori → T → ℂ
  centralizerDL : tori → U → ℂ
  sign : ℂ
  sign_ne_zero : sign ≠ 0
  chosen : E ≃ unipotents
  canonical : E ≃ unipotents
  chosen_coefficient : ∀ theta w, coefficient theta.val (upstairsDL w) =
    sign * coefficient (chosen theta).val (centralizerDL w)
  canonical_coefficient : ∀ theta w, coefficient theta.val (upstairsDL w) =
    sign * coefficient (canonical theta).val (centralizerDL w)
  classical_uniqueness : ∀ u v : unipotents,
    (∀ w, coefficient u.val (centralizerDL w) = coefficient v.val (centralizerDL w)) → u = v
  canonical_label : ∀ i, (canonical ⟨family i, hfamily i⟩).val = unipotent i
  component : Type
  componentCode : component ≃ Fin 3
  componentLine : component ≃ SeriesLines M E
  componentAction : component → Equiv.Perm unipotents
  component_equivariance : ∀ c (theta : E),
    chosen ⟨theta.val.twist ((componentLine c).val.comp (QuotientGroup.mk' M)),
      ((componentLine c).property theta.val).mp theta.property⟩ =
    componentAction c (chosen theta)
  factor_action : ∀ c i (u : unipotents), u.val = unipotent i →
    (componentAction c u).val = unipotent ((rot^[((componentCode c).val)]) i)

variable {T U : Type*} [Group T] [Finite T] [Group U] [Finite U]
  (M : Subgroup T) [M.Normal] (E : Set (Irr T))
  (family : Triple 3 → Irr T) (hfamily : ∀ i, family i ∈ E)
  (unipotent : Triple 3 → Irr U)
  (D : Source M E family hfamily unipotent)

/-- At this actual classical parameter, the two whole-series maps coincide. -/
theorem same_parameter_comparison (theta : E) : D.chosen theta = D.canonical theta := by
  apply D.classical_uniqueness
  intro w
  exact mul_left_cancel₀ D.sign_ne_zero
    ((D.chosen_coefficient theta w).symm.trans (D.canonical_coefficient theta w))

variable {N : Type*} [Group N] [Finite N]
  (pi : T →* N) (S : Subgroup N) [S.Normal]
  (himage : M ≤ S.comap pi)
  (rho : Triple 3 → OrdinaryIrreducibleCharacter N)
  (hinflate : ∀ i t, family i t = (rho i).character (pi t))
  (hinjective : Function.Injective unipotent)

include D himage hinflate hinjective in
/-- Actual equal irreducible restrictions force the same cyclic label orbit.
The quotient line and its membership in the literal stabilizer are derived. -/
theorem same_restriction_orbit (i j : Triple 3) (chi : Irr S)
    (hi : ∀ s : S, (rho i).character (s : N) = chi s)
    (hj : ∀ s : S, (rho j).character (s : N) = chi s) :
    ∃ k : Fin 3, j = (rot^[k.val]) i := by
  let X : CharacterExtensions S chi := ⟨Irr.ofOrdinary (rho i), hi⟩
  let Y : CharacterExtensions S chi := ⟨Irr.ofOrdinary (rho j), hj⟩
  obtain ⟨ell, hell, _⟩ := CharacterExtensions.existsUnique_twist S chi X Y
  let ellUp : T ⧸ M →* ℂˣ := ell.comp (QuotientGroup.map M S pi himage)
  have htwist : (family i).twist (ellUp.comp (QuotientGroup.mk' M)) = family j := by
    apply Irr.ext
    intro t
    have hv := congrArg (fun Z : CharacterExtensions S chi => Z (pi t)) hell
    rw [CharacterExtensions.smul_apply] at hv
    rw [Irr.twist_apply, hinflate i t, hinflate j t]
    exact hv
  have hshift : D.translate ellUp D.base = D.base := by
    apply D.disjoint _ _ (family j)
    · rw [← htwist]
      apply (D.translation ellUp D.base (family i)).mp
      rw [D.base_eq]
      exact hfamily i
    · rw [D.base_eq]
      exact hfamily j
  have hstabilizes : ∀ theta : Irr T, theta ∈ E ↔
      theta.twist (ellUp.comp (QuotientGroup.mk' M)) ∈ E := by
    intro theta
    simpa only [hshift, D.base_eq] using D.translation ellUp D.base theta
  let c := D.componentLine.symm ⟨ellUp, hstabilizes⟩
  have hc : (D.componentLine c).val = ellUp :=
    congrArg Subtype.val (D.componentLine.apply_symm_apply ⟨ellUp, hstabilizes⟩)
  have hlabel (k : Triple 3) :
      (D.chosen ⟨family k, hfamily k⟩).val = unipotent k :=
    (congrArg Subtype.val (same_parameter_comparison M E family hfamily unipotent D _)).trans
      (D.canonical_label k)
  have heq : (⟨(family i).twist ((D.componentLine c).val.comp (QuotientGroup.mk' M)),
      ((D.componentLine c).property (family i)).mp (hfamily i)⟩ : E) =
      ⟨family j, hfamily j⟩ := by
    apply Subtype.ext
    simpa only [hc] using htwist
  have hcomp := D.component_equivariance c ⟨family i, hfamily i⟩
  rw [heq] at hcomp
  refine ⟨D.componentCode c, hinjective ?_⟩
  exact (hlabel j).symm.trans ((congrArg Subtype.val hcomp).trans
    (D.factor_action c i (D.chosen ⟨family i, hfamily i⟩) (hlabel i)))

include D himage hinflate hinjective in
/-- Both original orientations have cubic field, on their literal simple
restriction. The upper cubic bound and conjugation are supplied by the SAME
retained canonical Jordan endpoint, not by an independent character choice. -/
theorem original_restriction_field (hpi : Function.Surjective pi)
    (i : Triple 3) (horiented : i = (0,1,2) ∨ i = (0,2,1))
    (chi : Irr S) (hrestrict : ∀ s : S, (rho i).character (s : N) = chi s)
    (hupper : (family i).field ≤ cyclotomicField 3)
    (hconjugate : ∀ t, star (family i t) = family (flip i) t) :
    chi.field = cyclotomicField 3 := by
  have hnonreal : ¬ ∀ s : S, star (chi s) = chi s := by
    intro hreal
    have hflipRestrict (s : S) : (rho (flip i)).character (s : N) = chi s := by
      obtain ⟨t, ht⟩ := hpi (s : N)
      have h0 := (hinflate i t).trans (congrArg (rho i).character ht)
      have h1 := (hinflate (flip i) t).trans (congrArg (rho (flip i)).character ht)
      exact h1.symm.trans ((hconjugate t).symm.trans
        ((congrArg star h0).trans ((congrArg star (hrestrict s)).trans (hreal s))))
    obtain ⟨k, hk⟩ := same_restriction_orbit M E family hfamily unipotent D
      pi S himage rho hinflate hinjective i (flip i) chi hrestrict hflipRestrict
    have hsep : ∀ k : Fin 3, flip i ≠ (rot^[k.val]) i := by
      rcases horiented with rfl | rfl <;> decide
    exact hsep k hk
  have hfieldEq : (family i).field = (rho i).field := by
    change characterField (family i : T → ℂ) = characterField (rho i).character
    rw [show (family i : T → ℂ) = (rho i).character ∘ pi from funext (hinflate i)]
    exact characterField_comp_eq_of_surjective _ _ hpi
  have hchiUpper : chi.field ≤ cyclotomicField 3 := by
    have hr : (rho i).character ∘ S.subtype = (chi : S → ℂ) := funext hrestrict
    change characterField (chi : S → ℂ) ≤ cyclotomicField 3
    rw [← hr]
    have hrhoUpper : (rho i).field ≤ cyclotomicField 3 := by
      rw [← hfieldEq]
      exact hupper
    exact (characterField_comp_le _ _).trans hrhoUpper
  have hnotBot : chi.field ≠ ⊥ := by
    intro hb
    apply hnonreal
    intro s
    have hm := mem_characterField (chi : S → ℂ) s
    change chi s ∈ chi.field at hm
    rw [hb] at hm
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hm
    rw [← hr]
    simp
  letI : FiniteDimensional ℚ chi.field := FiniteDimensional.of_injective
    (IntermediateField.inclusion hchiUpper).toLinearMap
    (IntermediateField.inclusion hchiUpper).injective
  have hpos : 0 < Module.finrank ℚ chi.field := Module.finrank_pos
  have hneOne : Module.finrank ℚ chi.field ≠ 1 := by
    intro h
    exact hnotBot (IntermediateField.finrank_eq_one_iff.mp h)
  have hdegree : Module.finrank ℚ (cyclotomicField 3) = 2 := by
    rw [cyclotomicField_finrank]
    decide
  apply IntermediateField.eq_of_le_of_finrank_le hchiUpper
  change Module.finrank ℚ (cyclotomicField 3) ≤ Module.finrank ℚ chi.field
  omega

end Feit.E6ZeroOrientedClassicalRestrictionR58
