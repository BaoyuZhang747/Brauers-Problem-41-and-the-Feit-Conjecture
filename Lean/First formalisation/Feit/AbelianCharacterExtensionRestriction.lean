import Feit.CharacterExtensionRestrictionSurjective

/-! Prescribing the middle ordinary extension when the full quotient is
abelian. Restriction of actual quotient lines is surjective by finite-abelian
duality. The initial extension is supplied exactly as in the source; no
cyclicity of the ambient quotient or desired middle extension existence is
assumed. -/

noncomputable section
namespace Feit.AbelianCharacterExtensionRestriction

open scoped IsMulCommutative

theorem exists_line_extension_killing_normal
    {A : Type*} [Group A] [Finite A] (N B : Subgroup A) [N.Normal]
    [IsMulCommutative (A ⧸ N)] (χ : B →* ℂˣ)
    (hχ : N.subgroupOf B ≤ χ.ker) :
    ∃ ψ : A →* ℂˣ, N ≤ ψ.ker ∧ ψ.comp B.subtype = χ := by
  let q := QuotientGroup.mk' N
  let f := q.subgroupMap B
  have hf : Function.Surjective f := q.subgroupMap_surjective B
  have hk : f.ker ≤ χ.ker := by
    change (q.subgroupMap B).ker ≤ χ.ker
    rw [Subgroup.ker_subgroupMap]
    change (QuotientGroup.mk' N).ker.subgroupOf B ≤ χ.ker
    rw [QuotientGroup.ker_mk']
    exact hχ
  let χbar : B.map q →* ℂˣ := f.liftOfSurjective hf ⟨χ, hk⟩
  have hbar (b : B) : χbar (f b) = χ b :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  obtain ⟨ψbar, hψbar⟩ := CyclicCharacterRestriction.exists_extension (B.map q) χbar
  refine ⟨ψbar.comp q, ?_, ?_⟩
  · intro n hn
    change ψbar (QuotientGroup.mk' N n) = 1
    have hqn : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff _).mpr hn
    rw [hqn, map_one]
  · apply MonoidHom.ext
    intro b
    have h := DFunLike.congr_fun hψbar (f b)
    exact h.trans (hbar b)

open CharacterExtensions

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
  [IsMulCommutative (A ⧸ N)] (ρ : Irr N) (B : Subgroup A) (hNB : N ≤ B)

theorem exists_twist_restriction_eq (X : CharacterExtensions N ρ)
    (α : CharacterExtensions (N.subgroupOf B) (normalCharacter N ρ B hNB)) :
    ∃ ν : A ⧸ N →* ℂˣ, restriction N ρ B hNB (ν • X) = α := by
  obtain ⟨t, ht, _⟩ := existsUnique_twist (N.subgroupOf B)
    (normalCharacter N ρ B hNB) (restriction N ρ B hNB X) α
  let χ := t.comp (QuotientGroup.mk' (N.subgroupOf B))
  have hχ : N.subgroupOf B ≤ χ.ker := by
    intro n hn
    change t (QuotientGroup.mk' (N.subgroupOf B) n) = 1
    have hqn : QuotientGroup.mk' (N.subgroupOf B) n = 1 :=
      (QuotientGroup.eq_one_iff n).mpr hn
    rw [hqn, map_one]
  obtain ⟨ψ, hψ, hψB⟩ := exists_line_extension_killing_normal N B χ hχ
  let ν : A ⧸ N →* ℂˣ := QuotientGroup.lift N ψ hψ
  have hν : ν.comp (quotientInclusion N B) = t := by
    apply MonoidHom.ext
    intro q
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (N.subgroupOf B) q
    change ψ (b : A) = t (QuotientGroup.mk' (N.subgroupOf B) b)
    exact DFunLike.congr_fun hψB b
  refine ⟨ν, ?_⟩
  rw [restriction_smul, hν, ht]

theorem nonempty_prescribed_extension (X : CharacterExtensions N ρ)
    (α : Irr B) (hαρ : ∀ n : N, α ⟨n.val, hNB n.property⟩ = ρ n) :
    Nonempty (CharacterExtensions B α) := by
  let Y : CharacterExtensions (N.subgroupOf B) (normalCharacter N ρ B hNB) :=
    ⟨α, fun n => by
      rw [normalCharacter_apply]
      exact hαρ (Subgroup.subgroupOfEquivOfLe hNB n)⟩
  obtain ⟨ν, hν⟩ := exists_twist_restriction_eq N ρ B hNB X Y
  refine ⟨⟨(ν • X).val, fun b => ?_⟩⟩
  have hb := congrArg (fun Z : CharacterExtensions (N.subgroupOf B)
    (normalCharacter N ρ B hNB) => Z b) hν
  simpa only [restriction_apply] using hb

end Feit.AbelianCharacterExtensionRestriction
