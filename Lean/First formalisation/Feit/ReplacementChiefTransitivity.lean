import Feit.ChiefActionTransport
import Feit.ReplacementSectionAction
import Feit.ReplacementDerivedAction
import Feit.ComponentMatchedPair

/-! # Derived transitivity in the actual replacement subgroup

The original chief action is transported through the actual quotient
correspondence. The factor Z acts trivially on the perfect derived group,
so the same simple factors are already transitive under V. The final
permutation is exactly the one used by the component matched-pair theorem.
-/

noncomputable section
namespace Feit.ReplacementChiefTransitivity
open ReplacementQuotients ReplacementChiefGeometry ChiefFactorStructure

variable {G A S : Type} [Group G] [Group A] [Group S] [Finite S] [IsSimpleGroup S]
  {d : ℕ} (hna : ∃ x y : S, x * y ≠ y * x)
  (Z₀ R : Subgroup G) [Z₀.Normal] [R.Normal] (hZ₀R : Z₀ ≤ R)
  (Z V : Subgroup A) [Z.Normal] [V.Normal] (e : A ⧸ Z ≃* G ⧸ Z₀)
  (hcover : V ⊔ Z = ⊤) (hcentral : V ⊓ Z ≤ Subgroup.centralizer (V : Set A))
  [Group.IsPerfect (R ⧸ Z₀.subgroupOf R)]
  (F : R ⧸ Z₀.subgroupOf R ≃* (Fin d → S))

local notation "L" => correspondingSubgroup Z₀ Z e R
local notation "N" => derived V L
local notation "Nᵥ" => Subgroup.subgroupOf (derived V L) V
local notation "hZL" => kernel_le_corresponding Z₀ Z e R hZ₀R
local notation "eN" => Subgroup.subgroupOfEquivOfLe (le_trans (derived_le V L) inf_le_right)

local instance sectionPerfect : Group.IsPerfect (L ⧸ Z.subgroupOf L) :=
  correspondingSection_perfect Z₀ Z e R

include hna F in
omit [Group.IsPerfect (R ⧸ Z₀.subgroupOf R)] in
theorem section_centerless : Subgroup.center (L ⧸ Z.subgroupOf L) = ⊥ := by
  let E := (correspondingSectionEquiv Z₀ Z e R).trans F
  have hp : Subgroup.center (Fin d → S) = ⊥ := by
    rw [Subgroup.center_pi]
    simp only [SimpleProductAutomorphisms.center_eq_bot hna, Subgroup.pi_bot]
  apply le_bot_iff.mp
  intro x hx
  have he : E x ∈ Subgroup.center (Fin d → S) := (Subgroup.centerCongr E ⟨x, hx⟩).property
  rw [hp] at he
  exact E.injective (show E x = E 1 from (Subgroup.mem_bot.mp he).trans (map_one E).symm)

/-- The actual quotient map, on the normal group viewed inside V. -/
def projection : Nᵥ →* (Fin d → S) :=
  F.toMonoidHom.comp ((correspondingSectionEquiv Z₀ Z e R).toMonoidHom.comp
    ((derivedQuotientMap V Z L).comp (eN).toMonoidHom))

include hZ₀R hcover in
omit [Finite S] [IsSimpleGroup S] in
theorem projection_surjective : Function.Surjective (projection Z₀ R Z V e F) :=
  F.surjective.comp ((correspondingSectionEquiv Z₀ Z e R).surjective.comp
    ((derivedQuotientMap_surjective V Z L hZL hcover).comp (eN).surjective))

include hna hZ₀R hcover hcentral in
theorem projection_central : (projection Z₀ R Z V e F).ker ≤ Subgroup.center Nᵥ := by
  intro n hn
  have hf : F (correspondingSectionEquiv Z₀ Z e R (derivedQuotientMap V Z L (eN n))) = 1 := hn
  have hs : correspondingSectionEquiv Z₀ Z e R (derivedQuotientMap V Z L (eN n)) = 1 :=
    F.injective (hf.trans (map_one F).symm)
  have hnq : derivedQuotientMap V Z L (eN n) = 1 :=
    (correspondingSectionEquiv Z₀ Z e R).injective
      (hs.trans (map_one (correspondingSectionEquiv Z₀ Z e R)).symm)
  have hnC : eN n ∈ (C V Z).subgroupOf N := by
    rw [← derivedQuotientMap_kernel V Z L]
    exact hnq
  have hncenter : eN n ∈ Subgroup.center N := by
    rw [derived_center_eq V Z L hZL hcover hcentral
      (section_centerless hna Z₀ R Z e F)]
    exact hnC
  exact (Subgroup.centerCongr (eN).symm ⟨eN n, hncenter⟩).property

include hna hZ₀R hcover hcentral in
theorem projection_kernel : (projection Z₀ R Z V e F).ker = Subgroup.center Nᵥ :=
  ComponentWreathEmbedding.kernel_eq_center hna (projection Z₀ R Z V e F)
    (projection_surjective Z₀ R hZ₀R Z V e hcover F)
    (projection_central hna Z₀ R hZ₀R Z V e hcover hcentral F)

/-- The center-quotient isomorphism used in the actual component theorem. -/
def quotientEquiv : Nᵥ ⧸ Subgroup.center Nᵥ ≃* (Fin d → S) :=
  (QuotientGroup.quotientMulEquivOfEq
    (projection_kernel hna Z₀ R hZ₀R Z V e hcover hcentral F).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (projection Z₀ R Z V e F)
      (projection_surjective Z₀ R hZ₀R Z V e hcover F))

theorem quotientEquiv_projection :
    ComponentMatchedAssembly.centerQuotientProjection
      (quotientEquiv hna Z₀ R hZ₀R Z V e hcover hcentral F) = projection Z₀ R Z V e F := by
  ext n
  rfl

theorem action_lift (g : G) : ∃ a : A, ∀ n : Nᵥ,
    projection Z₀ R Z V e F (ChiefActionTransport.insideAction N V
      ((derived_le V L).trans inf_le_right) a n) =
      ((MulAut.congr F).toMonoidHom.comp (ChiefQuotient.action R Z₀)) g
        (projection Z₀ R Z V e F n) := by
  obtain ⟨a, ha⟩ := exists_matching_replacement_element Z₀ Z e g
  refine ⟨a, fun n => ?_⟩
  simp only [projection, ChiefActionTransport.insideAction, MonoidHom.comp_apply,
    MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.congr_apply,
    MulEquiv.trans_apply, MulEquiv.symm_symm,
    MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply]
  change F (correspondingSectionEquiv Z₀ Z e R
    (derivedQuotientMap V Z L (conjugationAction N a (eN n)))) =
      F (ChiefQuotient.action R Z₀ g
        (correspondingSectionEquiv Z₀ Z e R (derivedQuotientMap V Z L (eN n))))
  rw [derivedQuotientMap_conjugation,
    correspondingSectionEquiv_conjugation Z₀ Z e R a g ha]

theorem coordinate_action_simple
    (hmin : IsActionSimple (ChiefQuotient.action R Z₀)) :
    IsActionSimple ((CenterQuotientAutomorphisms.automorphismHom
      (projection Z₀ R Z V e F) (projection_surjective Z₀ R hZ₀R Z V e hcover F)
      (projection_kernel hna Z₀ R hZ₀R Z V e hcover hcentral F)).comp
        (conjugationAction Nᵥ)) := by
  let φ := projection Z₀ R Z V e F
  let hφ := projection_surjective Z₀ R hZ₀R Z V e hcover F
  let hk := projection_kernel hna Z₀ R hZ₀R Z V e hcover hcentral F
  let b := ChiefActionTransport.insideAction N V ((derived_le V L).trans inf_le_right)
  have hA := ChiefActionTransport.isActionSimple_of_equivariant_quotient
    ((MulAut.congr F).toMonoidHom.comp (ChiefQuotient.action R Z₀)) b φ hφ hk
    (isActionSimple_congr _ F hmin) (action_lift Z₀ R Z V e F)
  have hZ : ∀ z : Z, b z = 1 := by
    intro z
    apply ChiefActionTransport.insideAction_trivial_of_centralizes
    exact Subgroup.le_centralizer_iff.mp
      (Subgroup.commutator_eq_bot_iff_le_centralizer.mp
        (derived_commutes_Z V Z L hZL hcover hcentral))
  have hV := ChiefActionTransport.isActionSimple_restrict_factor V Z hcover
    ((CenterQuotientAutomorphisms.automorphismHom φ hφ hk).comp b)
    (fun z => by change CenterQuotientAutomorphisms.automorphismHom φ hφ hk (b z) = 1
                 rw [hZ z, map_one]) hA
  have hb : b.comp V.subtype = conjugationAction Nᵥ := by
    ext v n
    rfl
  change IsActionSimple ((CenterQuotientAutomorphisms.automorphismHom φ hφ hk).comp
    (b.comp V.subtype)) at hV
  rw [hb] at hV
  exact hV

theorem permutation_transitive
    (hmin : IsActionSimple (ChiefQuotient.action R Z₀)) (i j : Fin d) :
    ∃ v : V, ComponentMatchedAssembly.quotientPermutation hna
      (ComponentMatchedAssembly.centerQuotientProjection
        (quotientEquiv hna Z₀ R hZ₀R Z V e hcover hcentral F))
      (ComponentMatchedAssembly.centerQuotientProjection_central _)
      (conjugationImage Nᵥ) (ComponentMatchedAssembly.centerQuotientProjection_surjective _)
      ((conjugationAction Nᵥ).rangeRestrict v) i = j := by
  have h := coordinate_transitive hna _
    (coordinate_action_simple hna Z₀ R hZ₀R Z V e hcover hcentral F hmin) i j
  obtain ⟨v, hv⟩ := h
  refine ⟨v, ?_⟩
  simp only [ComponentMatchedAssembly.quotientPermutation, quotientEquiv_projection]
  exact hv

end Feit.ReplacementChiefTransitivity
