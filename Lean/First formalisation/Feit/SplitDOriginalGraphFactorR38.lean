import Feit.SplitDSameOriginalCarrierR38
import Feit.RationalS3ExtensionR11

/-! The original graph-factor extension, including the full S3 case.
The per-involution published extensions feed the retained rational S3 theorem.
The resulting single character is carried to the literal preimage under E. -/
noncomputable section
set_option Elab.async false
namespace Feit.SplitDOriginalGraphFactorR38
open CharacterExtensions

private theorem original_graph_preimage
    {S F Gamma A : Type*} [Group S] [Group F] [Group Gamma] [Group A] [Finite A]
    (rho : F × Gamma →* MulAut S) (E : S ⋊[rho] (F × Gamma) ≃* A) :
    let G : Gamma →* F × Gamma := (1 : Gamma →* F).prod (MonoidHom.id Gamma)
    let q : A →* F × Gamma := SemidirectProduct.rightHom.comp E.symm.toMonoidHom
    let N := q.ker
    let e0 : A ⧸ N ≃* F × Gamma := QuotientGroup.quotientKerEquivOfSurjective q
      (SemidirectProduct.rightHom_surjective.comp E.symm.surjective)
    let i2 := e0.symm.toMonoidHom.comp G
    ∃ eG : S ⋊[rho.comp G] Gamma ≃* quotientPreimage N i2.range,
      ∀ s, (eG s : A) = E ⟨s.left, (1, s.right)⟩ := by
  dsimp only
  let G : Gamma →* F × Gamma := (1 : Gamma →* F).prod (MonoidHom.id Gamma)
  have hcompat (g : Gamma) :
      (MonoidHom.id S).comp ((rho.comp G) g).toMonoidHom =
        (rho (G g)).toMonoidHom.comp (MonoidHom.id S) := by
    apply MonoidHom.ext
    intro s
    rfl
  let lift : S ⋊[rho.comp G] Gamma →* A :=
    E.toMonoidHom.comp (SemidirectProduct.map (MonoidHom.id S) G hcompat)
  let q : A →* F × Gamma := SemidirectProduct.rightHom.comp E.symm.toMonoidHom
  let N := q.ker
  let e0 : A ⧸ N ≃* F × Gamma := QuotientGroup.quotientKerEquivOfSurjective q
    (SemidirectProduct.rightHom_surjective.comp E.symm.surjective)
  let i2 := e0.symm.toMonoidHom.comp G
  let B := quotientPreimage N i2.range
  have hlift (s : S ⋊[rho.comp G] Gamma) : lift s ∈ B := by
    change QuotientGroup.mk' N (lift s) ∈ i2.range
    refine ⟨s.right, ?_⟩
    apply e0.injective
    change e0 (e0.symm ((1 : F), s.right)) = q (lift s)
    rw [e0.apply_symm_apply]
    simp only [q, lift, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply]
    rfl
  let k : S ⋊[rho.comp G] Gamma →* B :=
    { toFun := fun s => ⟨lift s, hlift s⟩
      map_one' := Subtype.ext (map_one lift)
      map_mul' := fun s t => Subtype.ext (map_mul lift s t) }
  have hk : Function.Bijective k := by
    constructor
    · intro s t hst
      have he := E.injective (congrArg Subtype.val hst)
      apply SemidirectProduct.ext
      · exact congrArg (fun z : S ⋊[rho] (F × Gamma) => z.left) he
      · exact congrArg (fun z => z.right.2) he
    · intro b
      obtain ⟨g, hg⟩ := b.property
      have hq : q (b : A) = (1, g) := by
        have hh := congrArg e0 hg
        change e0 (e0.symm ((1 : F), g)) = q (b : A) at hh
        rw [e0.apply_symm_apply] at hh
        exact hh.symm
      refine ⟨⟨(E.symm (b : A)).left, g⟩, ?_⟩
      apply Subtype.ext
      change E ⟨(E.symm (b : A)).left, (1, g)⟩ = (b : A)
      have he : (⟨(E.symm (b : A)).left, (1, g)⟩ : S ⋊[rho] _) =
          E.symm (b : A) := by
        apply SemidirectProduct.ext
        · rfl
        · exact hq.symm
      exact (congrArg E he).trans (E.apply_symm_apply (b : A))
  exact ⟨MulEquiv.ofBijective k hk, fun _ => rfl⟩

section OriginalGraph
variable {S A : Type*} [Group S] [Finite S] [Group A] [Finite A]
  (phi : MulAut S) (Gamma : Subgroup (Equiv.Perm (Fin 3)))
  (rho : Subgroup.zpowers phi × Gamma →* MulAut S)
  (E : S ⋊[rho] (Subgroup.zpowers phi × Gamma) ≃* A)

local notation "G" => MonoidHom.prod (1 : Gamma →* Subgroup.zpowers phi) (MonoidHom.id Gamma)
local notation "rhoG" => rho.comp G
local notation "q" => SemidirectProduct.rightHom.comp E.symm.toMonoidHom
local notation "N" => MonoidHom.ker q
local notation "e0" => QuotientGroup.quotientKerEquivOfSurjective q
  (SemidirectProduct.rightHom_surjective.comp E.symm.surjective)
local notation "i2" => MonoidHom.comp (MulEquiv.toMonoidHom (MulEquiv.symm e0)) G
local notation "E2" => MonoidHom.range i2
local notation "B2" => quotientPreimage N E2

set_option maxHeartbeats 800000 in
private theorem selected_graph_transport
    (chi : Irr S) (theta : Irr N)
    (htheta : ∀ n : N, theta n = chi (E.symm (n : A)).left)
    (Z : Irr (S ⋊[rhoG] Gamma)) (hZfield : Z.field = ⊥)
    (hZ : ∀ s : S, Z (SemidirectProduct.inl s) = chi s) :
    ∃ eG : S ⋊[rhoG] Gamma ≃* B2,
      (∀ s, (eG s : A) = E ⟨s.left, (1, s.right)⟩) ∧
      ∃ Y2 : OnPreimage N theta E2,
        (∀ b : B2, Y2 b = Z (eG.symm b)) ∧ Y2.val.field = ⊥ ∧
        ∀ (hB2 : BrauerRealisationInput B2)
          (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
          (hfix : FixesFieldInCyclotomicClosure
            (normalCharacter N theta B2 (le_quotientPreimage N E2)).field sigma),
          galois ((N).subgroupOf B2) (normalCharacter N theta B2
            (le_quotientPreimage N E2)) hB2 sigma hfix Y2 = Y2 := by
  classical
  have hpreimage : ∃ eG : S ⋊[rhoG] Gamma ≃* B2,
      ∀ s, (eG s : A) = E ⟨s.left, (1, s.right)⟩ :=
    original_graph_preimage rho E
  obtain ⟨eG, hEG⟩ := hpreimage
  have hcoords (b : B2) : E.symm (b : A) =
      ⟨(eG.symm b).left, (1, (eG.symm b).right)⟩ := by
    have hh := congrArg E.symm (hEG (eG.symm b))
    simpa only [eG.apply_symm_apply, E.symm_apply_apply] using hh
  let Yval : Irr B2 :=
    Irr.ofOrdinary (Z.realization.pullback eG.symm.toMonoidHom eG.symm.surjective)
  have hnormal (n : (N).subgroupOf B2) :
      Yval (n : B2) = normalCharacter N theta B2 (le_quotientPreimage N E2) n := by
    rw [normalCharacter_apply, htheta]
    change Z.realization.character (eG.symm (n : B2)) =
      chi (E.symm ((n : B2) : A)).left
    rw [Z.realization_character]
    have hn : q ((n : B2) : A) = 1 := n.property
    have hr : (eG.symm (n : B2)).right = 1 :=
      (congrArg (fun z => z.right.2) (hcoords (n : B2))).symm.trans
        (congrArg Prod.snd hn)
    have he : eG.symm (n : B2) =
        SemidirectProduct.inl (E.symm ((n : B2) : A)).left := by
      apply SemidirectProduct.ext
      · exact (congrArg SemidirectProduct.left (hcoords (n : B2))).symm
      · exact hr
    rw [he]
    exact hZ _
  let Y2 : OnPreimage N theta E2 := ⟨Yval, hnormal⟩
  have hY (b : B2) : Y2 b = Z (eG.symm b) := by
    change Z.realization.character (eG.symm b) = Z (eG.symm b)
    exact congrFun Z.realization_character (eG.symm b)
  have hYfield : Y2.val.field = ⊥ := by
    change characterField (Yval : B2 → ℂ) = ⊥
    have hv : (Yval : B2 → ℂ) = (Z : S ⋊[rhoG] Gamma → ℂ) ∘ eG.symm := funext hY
    rw [hv, characterField_comp_eq_of_surjective _ _ eG.symm.surjective]
    exact hZfield
  refine ⟨eG, hEG, Y2, hY, hYfield, ?_⟩
  intro hB2 sigma hfix
  apply Subtype.ext
  change Irr.galoisConjugate hB2 sigma Y2.val = Y2.val
  apply (Irr.galoisConjugate_eq_self_iff hB2 sigma Y2.val).mpr
  intro z hz
  rw [hYfield] at hz
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hz
  have hzrat : z = algebraMap ℚ cyclotomicClosure r := by
    apply Subtype.ext
    exact hr.symm
  rw [hzrat, sigma.commutes]

set_option maxHeartbeats 800000 in
/-- Derive the graph restriction from the original per-involution extensions,
retaining the same rho, normal character and literal inertia identification. -/
theorem graph_factor_extension
    (chi : Irr S) (theta : Irr N)
    (htheta : ∀ n : N, theta n = chi (E.symm (n : A)).left)
    (hMiddle : BrauerRealisationInput (S3SemidirectParityR11.middle Gamma rhoG))
    (hchi : chi.field = ⊥)
    (hinv : ∀ g : Gamma, ∀ s : S, chi (rhoG g s) = chi s)
    (hloc : ∀ J : Subgroup Gamma, Nat.card J = 2 →
      ∃ W : Irr (S ⋊[S3SemidirectParityR11.restrictedAction Gamma rhoG J] J),
        W.field = ⊥ ∧ ∀ s : S, W (SemidirectProduct.inl s) = chi s) :
    ∃ eG : S ⋊[rhoG] Gamma ≃* B2,
      (∀ s, (eG s : A) = E ⟨s.left, (1, s.right)⟩) ∧
      ∃ Z : Irr (S ⋊[rhoG] Gamma), Z.field = ⊥ ∧
        (∀ s : S, Z (SemidirectProduct.inl s) = chi s) ∧
        ∃ Y2 : OnPreimage N theta E2,
          (∀ b : B2, Y2 b = Z (eG.symm b)) ∧ Y2.val.field = ⊥ ∧
          ∀ (hB2 : BrauerRealisationInput B2)
            (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
            (hfix : FixesFieldInCyclotomicClosure
              (normalCharacter N theta B2 (le_quotientPreimage N E2)).field sigma),
            galois ((N).subgroupOf B2) (normalCharacter N theta B2
              (le_quotientPreimage N E2)) hB2 sigma hfix Y2 = Y2 := by
  classical
  have hrat : ∃ Z : Irr (S ⋊[rhoG] Gamma), Z.field = ⊥ ∧
      ∀ s : S, Z (SemidirectProduct.inl s) = chi s :=
    RationalS3ExtensionR11.exists_rational_extension Gamma rhoG chi hMiddle hchi hinv hloc
  obtain ⟨Z, hZfield, hZ⟩ := hrat
  obtain ⟨eG, hEG, Y2, hY, hYfield, hfixed⟩ :=
    selected_graph_transport phi Gamma rho E chi theta htheta Z hZfield hZ
  exact ⟨eG, hEG, Z, hZfield, hZ, Y2, hY, hYfield, hfixed⟩
end OriginalGraph
end Feit.SplitDOriginalGraphFactorR38
