import Feit.FiberBiregularCharacterR2
import Feit.SourceOddMultiplicityDualityR2

/-! A rational invariant pair with actual odd restriction multiplicity
constructs the source matched pair. The virtual permutation character and
identity duality are derived. This is the final constructive bridge used by
fin:twice-odd, not its still-separate constituent-existence argument. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.RationalOddRestrictionMatchedPairR2
open ProjectiveMatrixDuality OddDualityFiberGeometryR2 SourceOddDualitySystemsR2

private theorem rational_star {G : Type} [Group G] (χ : Irr G)
    (hrat : χ.field = ⊥) (g : G) : star (χ g) = χ g := by
  have hg : χ g ∈ (⊥ : IntermediateField ℚ ℂ) := hrat ▸ mem_characterField χ g
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hg
  rw [← hq]
  simp

variable {A : Type} [Group A] [Finite A]
  (N H : Subgroup A) [N.Normal]
  (χ : Irr N) (β : Irr (N ⊓ H : Subgroup A))
  (hcover : N ⊔ H = ⊤)
  (hχ : ∀ a : A, ∀ n : N, χ (conjugationAction N a n) = χ n)
  (hβ : ∀ h : H, ∀ m : (N ⊓ H : Subgroup A),
    β (CoprimeMultiplicitySourceGeometryR2.intersectionAction N H h m) = β m)
  (hχrat : χ.field = ⊥) (hβrat : β.field = ⊥)
  (hC : Subgroup.centralizer (N : Set A) ≤ H) (hM : N ⊓ H < N)
  (hm : Odd (RestrictionSelectedRationalR2.multiplicity N H χ β))
  (hA : BrauerRealisationInput (UpperCover N H χ β hcover hχ hβ))
  (hB : BrauerRealisationInput (LowerCover N H χ β hcover hχ hβ))
  (hG : BrauerRealisationInput (CentralCocycleExtension.Extension (normal N H)
    (tensorFactor N H χ β hcover hχ hβ)))
  (hQ : BrauerRealisationInput (CentralCocycleExtension.Extension (normal N H)
    (tensorFactor N H χ β hcover hχ hβ) ⧸
      CentralCocycleExtension.normal (normal N H) (tensorFactor N H χ β hcover hχ hβ)))

include hχrat hβrat hC hM hm hA hB hG hQ in
theorem exists_matched_pair :
    ∃ D : CyclotomicMatchedPairRealization N χ.realization (conjugationImage N),
      ∃ f : (N ⊓ H : Subgroup A) ≃* (D.normal ⊓ D.lower : Subgroup D.ambient),
        (∀ x, D.normalEquiv ⟨(f x).val, (f x).property.1⟩ = ⟨x.val, x.property.1⟩) ∧
        (∀ x, D.pair.alpha.character (f x) = β x) := by
  have hfields : χ.field ≤ β.field := by rw [hχrat, hβrat]
  have hd : (normal N H).map (1 : MulAut (Ambient N H)).toMonoidHom = normal N H := by
    change (normal N H).map (MonoidHom.id _) = _
    exact Subgroup.map_id _
  have hnormal : normalAutomorphism (normal N H) 1 hd = 1 := by
    apply MulEquiv.ext
    intro n
    apply Subtype.ext
    rfl
  have hdual (n : normal N H) :
      theta N H χ β ((normalAutomorphism (normal N H) 1 hd).symm n) =
        star (theta N H χ β n) := by
    rw [hnormal]
    change theta N H χ β n = star (theta N H χ β n)
    simp only [theta_apply, star_mul, rational_star χ hχrat,
      rational_star β hβrat]
    exact mul_comm _ _
  apply SourceOddMultiplicityDualityR2.exists_matched_pair N H χ β hcover hχ hβ hfields hC hM
    (FiberBiregularCharacterR2.virtualCharacter N H)
    (FiberBiregularCharacterR2.diagonal_kernel N H hC)
    (FiberBiregularCharacterR2.rational_values N H)
    (RestrictionSelectedRationalR2.multiplicity N H χ β : ℤ) hm.natCast
    (by simpa only [Int.cast_natCast] using FiberBiregularCharacterR2.pairing N H χ β)
    1 hd (fun _ => rfl) (fun _ => rfl) hdual hA hB hG hQ

end Feit.RationalOddRestrictionMatchedPairR2
