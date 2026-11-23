import Feit.B3MixedOriginalRootPairR51
import Feit.LinearCharacterGalois

/-! Attach the original mixed lower line to its literal central sign.
The faithful short-root square and the central-trivial enlargement are
separate constructions; both preserve the same field Q(zeta_(4p)). -/

noncomputable section
set_option Elab.async false
namespace Feit.B3MixedOriginalLowerCentreR51
open scoped MatrixGroups
open B3MixedOriginalRootPairR51

variable {F G : Type*} [Field F] [Group G] [Finite G]

theorem original_faithful_lower (p : ℕ) [CharP F p]
    (hp : 0 < p) (hoddp : Odd p) (hoddF : (2 : F) ≠ 0)
    (shortRoot : SL(2, F) →* G) (hshort : Function.Injective shortRoot)
    (longRoot : Multiplicative F →* G) (hlong : Function.Injective longRoot)
    (hcomm : Commute (shortRoot FieldPrimeCyclicTwelveMatricesR32.quarter)
      (longRoot (Multiplicative.ofAdd (1 : F))))
    (z : G) (hz : shortRoot (SL2BruhatCoordinatesR19.diagonal (-1 : F) (by simp)) = z)
    (zeta : ℂˣ) (hzeta : IsPrimitiveRoot (zeta : ℂ) p) :
    let u := shortRoot FieldPrimeCyclicTwelveMatricesR32.quarter
    let v := longRoot (Multiplicative.ofAdd (1 : F))
    let M := Subgroup.zpowers u ⊔ Subgroup.zpowers v
    ∃ hzM : z ∈ M, ∃ beta : M →* ℂˣ,
      (beta ⟨u, Subgroup.mem_sup_left (Subgroup.mem_zpowers u)⟩ : ℂ) = Complex.I ∧
      beta ⟨v, Subgroup.mem_sup_right (Subgroup.mem_zpowers v)⟩ = zeta ∧
      (beta ⟨z, hzM⟩ : ℂ) = -1 ∧
      characterField (fun m => (beta m : ℂ)) = cyclotomicField (4 * p) := by
  dsimp only
  let u := shortRoot FieldPrimeCyclicTwelveMatricesR32.quarter
  let v := longRoot (Multiplicative.ofAdd (1 : F))
  let M := Subgroup.zpowers u ⊔ Subgroup.zpowers v
  obtain ⟨hu, hv⟩ := original_root_orders p hoddF shortRoot hshort longRoot hlong
  have hs : u ^ 2 = z := original_root_square shortRoot z hz
  have hzM : z ∈ M := by
    rw [← hs]
    exact M.pow_mem (Subgroup.mem_sup_left (Subgroup.mem_zpowers u)) 2
  obtain ⟨beta, hbu, hbv, hfield⟩ := original_pair_line u v p hp hoddp hu hv hcomm zeta hzeta
  refine ⟨hzM, beta, hbu, hbv, ?_, hfield⟩
  have he : (⟨z, hzM⟩ : M) =
      (⟨u, Subgroup.mem_sup_left (Subgroup.mem_zpowers u)⟩ : M) ^ 2 := Subtype.ext hs.symm
  rw [he, map_pow, Units.val_pow_eq_pow_val, hbu, Complex.I_sq]

theorem central_trivial_line (Z M : Subgroup G)
    (hc : ∀ z : Z, ∀ m : M, Commute (z : G) (m : G)) (hd : Disjoint Z M)
    (beta : M →* ℂˣ) :
    ∃ beta0 : (Z ⊔ M : Subgroup G) →* ℂˣ,
      (∀ z : Z, beta0 (Subgroup.inclusion (show Z ≤ Z ⊔ M from le_sup_left) z) = 1) ∧
      (∀ m : M, beta0 (Subgroup.inclusion (show M ≤ Z ⊔ M from le_sup_right) m) = beta m) ∧
      characterField (fun m => (beta0 m : ℂ)) = characterField (fun m => (beta m : ℂ)) := by
  let e := FixedCoverCarrierLineR36.productEquiv Z M hc hd
  let beta0 : (Z ⊔ M : Subgroup G) →* ℂˣ :=
    (beta.comp (MonoidHom.snd Z M)).comp e.symm.toMonoidHom
  have hb (z : Z) (m : M) : beta0 (e (z, m)) = beta m := by
    simp only [beta0, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply]
    rfl
  refine ⟨beta0, ?_, ?_, ?_⟩
  · intro z
    have he : Subgroup.inclusion (show Z ≤ Z ⊔ M from le_sup_left) z = e (z, 1) := by
      apply Subtype.ext
      simp only [Subgroup.coe_inclusion, e, FixedCoverCarrierLineR36.productEquiv_apply,
        OneMemClass.coe_one, mul_one]
    rw [he, hb, map_one]
  · intro m
    have he : Subgroup.inclusion (show M ≤ Z ⊔ M from le_sup_right) m = e (1, m) := by
      apply Subtype.ext
      simp only [Subgroup.coe_inclusion, e, FixedCoverCarrierLineR36.productEquiv_apply,
        OneMemClass.coe_one, one_mul]
    rw [he, hb]
  · have hs : Function.Surjective (fun x : (Z ⊔ M : Subgroup G) => (e.symm x).2) := by
      intro m
      exact ⟨e (1, m), congrArg Prod.snd (e.symm_apply_apply (1, m))⟩
    exact characterField_comp_eq_of_surjective (fun m => (beta m : ℂ)) _ hs

theorem line_fixed_from_original_field {H : Type*} [Group H] [Finite H]
    (beta : H →* ℂˣ) (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    (hfield : characterField (fun m => (beta m : ℂ)) ≤ K)
    (sigma : (IntermediateField.restrict hK).fixingSubgroup) :
    LinearCharacterGalois.coefficient sigma.val beta = beta := by
  apply MonoidHom.ext
  intro m
  apply Units.ext
  change (sigma.val (LinearCharacterGalois.closure beta m : cyclotomicClosure) : ℂ) = (beta m : ℂ)
  have hm : (LinearCharacterGalois.closure beta m : cyclotomicClosure) ∈
      IntermediateField.restrict hK := by
    apply (IntermediateField.mem_restrict hK _).mpr
    rw [LinearCharacterGalois.closure_coe]
    exact hfield (mem_characterField (fun m => (beta m : ℂ)) m)
  have he := (IntermediateField.mem_fixingSubgroup_iff (IntermediateField.restrict hK)
    sigma.val).mp sigma.property _ hm
  exact (congrArg (fun x : cyclotomicClosure => (x : ℂ)) he).trans
    (LinearCharacterGalois.closure_coe beta m)

end Feit.B3MixedOriginalLowerCentreR51
