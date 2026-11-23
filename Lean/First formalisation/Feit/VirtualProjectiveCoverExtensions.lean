import Feit.VirtualProjectivePairing

/-!
# The virtual-character conclusion on a constructed finite common cover

This transport theorem accepts genuine ordinary extensions on a finite
cocycle cover. The final invariant-character construction supplies them;
no source proposition is claimed from this intermediate interface alone.
-/

noncomputable section
namespace Feit.VirtualProjective
open CentralCocycleExtension

universe u v
variable {A : Type u} {Z : Type v} [Group A] [CommGroup Z] [Finite A] [Finite Z]
  (N : Subgroup A) [N.Normal]
  (α : NormalizedCentralCocycle (A ⧸ N) Z) (H : Subgroup A)

theorem extensions_on_cover
    (hcover : N ⊔ H = ⊤) (hC : Subgroup.centralizer (N : Set A) ≤ H)
    (χ : Irr N) (θ : Irr (N.subgroupOf H))
    (hexX : ∃ X0 : Irr (Extension N α), ∀ n : N, X0 (normalInclusion N α n) = χ n)
    (hexY : ∃ Y : Irr (lower N α H), ∀ m : N.subgroupOf H,
      Y (lowerNormalInclusion N α H m) = θ m)
    (hfields : χ.field ≤ θ.field)
    (β : VirtualCharacter (VirtualDiagonalCentralizer.Quotient N H hC))
    (hvalues : ∀ q, VirtualCharacter.character β q ∈ θ.field)
    (hpairing : characterInnerProduct
      (fun x : N × N.subgroupOf H => VirtualCharacter.character
        (VirtualCharacter.inflate (VirtualDiagonalCentralizer.quotientMap N H hC)
          (VirtualDiagonalCentralizer.quotientMap_surjective N H hC) β)
        (VirtualDiagonalCentralizer.normalProductInclusion N H x))
      (fun x => χ x.1 * star (θ x.2)) = 1)
    (hBrauer : ∀ (G : Type (max u v)) [Group G] [Finite G], BrauerRealisationInput G) :
    ∃ X : Irr (Extension N α), ∃ Y : Irr (lower N α H),
      (∀ n : N, X (normalInclusion N α n) = χ n) ∧
      (∀ m : N.subgroupOf H, Y (lowerNormalInclusion N α H m) = θ m) ∧
      (∀ c : Subgroup.centralizer (normal N α : Set (Extension N α)),
        X c.val / X 1 = Y ⟨c.val, centralizer_normal_le_lower N α H hC c.property⟩ / Y 1) ∧
      (∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        FixesFieldInCyclotomicClosure θ.field σ →
        ∃ a : (Extension N α ⧸ normal N α) →* ℂˣ,
          Irr.galoisConjugate (hBrauer (Extension N α)) σ X =
            X.twist (a.comp (QuotientGroup.mk' (normal N α))) ∧
          Irr.galoisConjugate (hBrauer (lower N α H)) σ Y =
            Y.twist (a.comp ((QuotientGroup.mk' (normal N α)).comp (lower N α H).subtype))) := by
  have hx : ∃ X0 : Irr (Extension N α), ∀ n : normal N α,
      X0 n.val = normalCharacter N α χ n := by
    obtain ⟨X0, hX0⟩ := hexX
    refine ⟨X0, fun n => ?_⟩
    have hn : normalInclusion N α ((normalEquiv N α).symm n) = n.val := by
      exact congrArg Subtype.val ((normalEquiv N α).apply_symm_apply n)
    simpa only [hn, normalCharacter_apply] using hX0 ((normalEquiv N α).symm n)
  have hy : ∃ Y : Irr (lower N α H), ∀ m : (normal N α).subgroupOf (lower N α H),
      Y m.val = intersectionCharacter N α H θ m := by
    obtain ⟨Y, hY⟩ := hexY
    refine ⟨Y, fun m => ?_⟩
    have hm : lowerNormalInclusion N α H (intersectionEquiv N α H m) = m.val := by
      change ((intersectionEquiv N α H).symm (intersectionEquiv N α H m)).val = m.val
      rw [MulEquiv.symm_apply_apply]
    simpa only [hm, intersectionCharacter_apply] using hY (intersectionEquiv N α H m)
  have hfield : (normalCharacter N α χ).field ≤ (intersectionCharacter N α H θ).field := by
    simpa only [normalCharacter_field, intersectionCharacter_field] using hfields
  have hval : ∀ q, VirtualCharacter.character (inflatedBeta N α H hC β) q ∈
      (intersectionCharacter N α H θ).field := by
    simpa only [intersectionCharacter_field] using inflatedBeta_values N α H hC β θ.field hvalues
  have hpair := (inflatedBeta_pairing N α H hC χ θ β).trans hpairing
  obtain ⟨X, Y, hX, hY, hc, hσ⟩ :=
    VirtualCentralizer.extensions_with_common_return_and_normalized_centralizer
      (normal N α) (lower N α H) (normal_sup_lower N α H hcover)
      (centralizer_normal_le_lower N α H hC)
      (normalCharacter N α χ) (intersectionCharacter N α H θ)
      hx hy hfield (inflatedBeta N α H hC β) hval hpair
      (hBrauer _) (hBrauer _) (hBrauer _) (hBrauer _) (hBrauer _)
  refine ⟨X, Y, ?_, ?_, hc, ?_⟩
  · intro n
    simpa only [normalEquiv_coe, normalCharacter_apply, MulEquiv.symm_apply_apply] using
      hX (normalEquiv N α n)
  · intro m
    change Y ((intersectionEquiv N α H).symm m).val = θ m
    simpa only [intersectionCharacter_apply, MulEquiv.apply_symm_apply] using
      hY ((intersectionEquiv N α H).symm m)
  · intro σ hfix
    apply hσ σ
    simpa only [intersectionCharacter_field] using hfix

end Feit.VirtualProjective
