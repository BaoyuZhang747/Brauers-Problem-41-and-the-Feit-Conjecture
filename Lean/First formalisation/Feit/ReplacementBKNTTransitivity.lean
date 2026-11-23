import Feit.LadischBKNTInvariance
import Feit.ReplacementSectionAction
import Feit.ChiefActionTransport
import Feit.BKNTFactorAction

/-! Actual BKNT factor-preimage transitivity for the replacement chief
group. Original chief minimality is transported through the natural section
maps; the factor Z acts trivially on the quotient, so V already acts
transitively. No factor-transitivity hypothesis is supplied. -/

noncomputable section
namespace Feit.ReplacementBKNTTransitivity
open ReplacementQuotients ReplacementChiefGeometry ChiefFactorStructure

variable {G A S : Type} [Group G] [Group A] [Group S] [Finite S] [IsSimpleGroup S]
  {d : ℕ} (hna : ∃ x y : S, x * y ≠ y * x)
  (Z₀ R : Subgroup G) [Z₀.Normal] [R.Normal] (hZ₀R : Z₀ ≤ R)
  (Z V : Subgroup A) [Z.Normal] [V.Normal] (e : A ⧸ Z ≃* G ⧸ Z₀)
  (hcover : V ⊔ Z = ⊤) (hcentral : V ⊓ Z ≤ Subgroup.centralizer (V : Set A))
  (F : R ⧸ Z₀.subgroupOf R ≃* (Fin d → S))

local notation "L" => correspondingSubgroup Z₀ Z e R
local notation "K" => K1 V L
local notation "hZL" => kernel_le_corresponding Z₀ Z e R hZ₀R

include hna F in
theorem section_centerless : Subgroup.center (L ⧸ Z.subgroupOf L) = ⊥ := by
  let E := (correspondingSectionEquiv Z₀ Z e R).trans F
  have hp : Subgroup.center (Fin d → S) = ⊥ := by
    rw [Subgroup.center_pi]
    simp only [SimpleProductAutomorphisms.center_eq_bot hna, Subgroup.pi_bot]
  apply le_bot_iff.mp
  intro x hx
  have he : E x ∈ Subgroup.center (Fin d → S) := (Subgroup.centerCongr E ⟨x, hx⟩).property
  rw [hp] at he
  exact E.injective ((Subgroup.mem_bot.mp he).trans (map_one E).symm)

def projection : K →* (Fin d → S) :=
  F.toMonoidHom.comp ((correspondingSectionEquiv Z₀ Z e R).toMonoidHom.comp
    (quotientMap V Z L))

include hZ₀R hcover in
theorem projection_surjective : Function.Surjective (projection Z₀ R Z V e F) :=
  F.surjective.comp ((correspondingSectionEquiv Z₀ Z e R).surjective.comp
    (quotientMap_surjective V Z L hZL hcover))

include hna hZ₀R hcover hcentral in
theorem projection_kernel : (projection Z₀ R Z V e F).ker = Subgroup.center K := by
  rw [center_eq_kernel V Z L hZL hcover hcentral (section_centerless hna Z₀ R Z e F),
    ← quotientMap_kernel V Z L]
  ext k
  constructor
  · intro h
    exact (correspondingSectionEquiv Z₀ Z e R).injective
      ((F.injective (h.trans (map_one F).symm)).trans
        (map_one (correspondingSectionEquiv Z₀ Z e R)).symm)
  · intro h
    change F (correspondingSectionEquiv Z₀ Z e R (quotientMap V Z L k)) = 1
    rw [show quotientMap V Z L k = 1 from h, map_one, map_one]

def quotientEquiv : K ⧸ Subgroup.center K ≃* (Fin d → S) :=
  (QuotientGroup.quotientMulEquivOfEq
    (projection_kernel hna Z₀ R hZ₀R Z V e hcover hcentral F).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (projection Z₀ R Z V e F)
      (projection_surjective Z₀ R hZ₀R Z V e hcover F))

@[simp] theorem quotientEquiv_mk (k : K) :
    quotientEquiv hna Z₀ R hZ₀R Z V e hcover hcentral F
      (QuotientGroup.mk' (Subgroup.center K) k) = projection Z₀ R Z V e F k := rfl

theorem quotientMap_conjugation (a : A) (k : K) :
    quotientMap V Z L (conjugationAction K a k) =
      ChiefQuotient.action L Z a (quotientMap V Z L k) := by
  change QuotientGroup.mk' (Z.subgroupOf L) _ =
    ChiefQuotient.action L Z a (QuotientGroup.mk' (Z.subgroupOf L) _)
  rw [ChiefQuotient.action_mk]
  rfl

theorem action_lift (g : G) : ∃ a : A, ∀ k : K,
    projection Z₀ R Z V e F (conjugationAction K a k) =
      ((MulAut.congr F).toMonoidHom.comp (ChiefQuotient.action R Z₀)) g
        (projection Z₀ R Z V e F k) := by
  obtain ⟨a, ha⟩ := exists_matching_replacement_element Z₀ Z e g
  refine ⟨a, fun k => ?_⟩
  simp only [projection, MonoidHom.comp_apply,
    MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.congr_apply,
    MulEquiv.trans_apply, MulEquiv.symm_symm,
    MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply]
  change F (correspondingSectionEquiv Z₀ Z e R
    (quotientMap V Z L (conjugationAction K a k))) =
      F (ChiefQuotient.action R Z₀ g
        (correspondingSectionEquiv Z₀ Z e R (quotientMap V Z L k)))
  rw [quotientMap_conjugation, correspondingSectionEquiv_conjugation Z₀ Z e R a g ha]

theorem denominator_action_trivial (z : Z) : ChiefQuotient.action L Z (z : A) = 1 := by
  ext x
  apply ambientSectionEmbedding_injective L Z
  rw [ambientSectionEmbedding_conjugation]
  have hz : QuotientGroup.mk' Z (z : A) = 1 := (QuotientGroup.eq_one_iff _).mpr z.property
  rw [hz, one_mul, inv_one, mul_one]
  rfl

def coordinateAction : A →* MulAut (Fin d → S) :=
  (CenterQuotientAutomorphisms.automorphismHom (projection Z₀ R Z V e F)
    (projection_surjective Z₀ R hZ₀R Z V e hcover F)
    (projection_kernel hna Z₀ R hZ₀R Z V e hcover hcentral F)).comp (conjugationAction K)

include hna hZ₀R hcover hcentral in
theorem coordinate_action_simple (hmin : IsActionSimple (ChiefQuotient.action R Z₀)) :
    IsActionSimple ((coordinateAction hna Z₀ R hZ₀R Z V e hcover hcentral F).comp V.subtype) := by
  let φ := projection Z₀ R Z V e F
  let hφ := projection_surjective Z₀ R hZ₀R Z V e hcover F
  let hk := projection_kernel hna Z₀ R hZ₀R Z V e hcover hcentral F
  have hA := ChiefActionTransport.isActionSimple_of_equivariant_quotient
    ((MulAut.congr F).toMonoidHom.comp (ChiefQuotient.action R Z₀))
    (conjugationAction K) φ hφ hk (isActionSimple_congr _ F hmin) (action_lift Z₀ R Z V e F)
  apply ChiefActionTransport.isActionSimple_restrict_factor V Z hcover _ ?_ hA
  intro z
  apply MulEquiv.ext
  intro x
  obtain ⟨k, rfl⟩ := hφ x
  change CenterQuotientAutomorphisms.automorphismHom φ hφ hk
    (conjugationAction K z) (φ k) = φ k
  rw [CenterQuotientAutomorphisms.automorphismHom_projection]
  change F (correspondingSectionEquiv Z₀ Z e R
    (quotientMap V Z L (conjugationAction K z k))) = _
  rw [quotientMap_conjugation, denominator_action_trivial Z₀ R Z e z]
  rfl

include hna hZ₀R hcover hcentral in
/-- The literal preimages of the simple factors are transitive under V. -/
theorem factorPreimage_transitive (hmin : IsActionSimple (ChiefQuotient.action R Z₀))
    (i j : Fin d) : ∃ v : V,
    (BKNT.factorPreimage K d (quotientEquiv hna Z₀ R hZ₀R Z V e hcover hcentral F) i).map
      (conjugationAction K (v : A)).toMonoidHom =
        BKNT.factorPreimage K d (quotientEquiv hna Z₀ R hZ₀R Z V e hcover hcentral F) j := by
  obtain ⟨v, hv⟩ := coordinate_transitive hna _
    (coordinate_action_simple hna Z₀ R hZ₀R Z V e hcover hcentral F hmin) i j
  refine ⟨v, BKNT.factorPreimage_map_of_projection hna K _
    (conjugationAction K (v : A))
    (coordinateAction hna Z₀ R hZ₀R Z V e hcover hcentral F v) ?_ i j hv⟩
  intro k
  change projection Z₀ R Z V e F (conjugationAction K v k) =
    CenterQuotientAutomorphisms.automorphismHom _ _ _ (conjugationAction K v)
      (projection Z₀ R Z V e F k)
  exact (CenterQuotientAutomorphisms.automorphismHom_projection _ _ _ _ _).symm

end Feit.ReplacementBKNTTransitivity
