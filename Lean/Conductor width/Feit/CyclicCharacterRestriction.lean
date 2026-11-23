import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Extending actual quotient lines

Mathlib's finite-abelian duality theorem supplies surjectivity of
restriction for complex linear characters. We apply it to an actual
cyclic quotient A/N: a line on B that kills B intersection N extends to
a line on A killing N. This is the twisting step in
`two_prime_extensions.tex`, lines 42--46. It does not assert existence
of an initial ordinary irreducible extension.
-/

noncomputable section
namespace Feit.CyclicCharacterRestriction

/-- Restriction is surjective for actual complex lines on a finite
abelian group. The required roots of unity are supplied by ℂ. -/
theorem exists_extension {G : Type*} [CommGroup G] [Finite G]
    (H : Subgroup G) (χ : H →* ℂˣ) :
    ∃ ψ : G →* ℂˣ, ψ.comp H.subtype = χ := by
  letI : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) :=
    HasEnoughRootsOfUnity.of_card_le (by rw [Complex.card_rootsOfUnity])
  obtain ⟨ψ, hψ⟩ := MonoidHom.domRestrict_surjective (M := ℂ) H χ
  exact ⟨ψ, hψ⟩

/-- A line on an intermediate subgroup of an actual finite cyclic
quotient extends while retaining the trivial action of N. In fact B
need not contain N: killing its actual intersection with N suffices. -/
theorem exists_extension_killing_normal
    {A : Type*} [Group A] [Finite A] (N B : Subgroup A) [N.Normal]
    [IsCyclic (A ⧸ N)] (χ : B →* ℂˣ)
    (hχ : N.subgroupOf B ≤ χ.ker) :
    ∃ ψ : A →* ℂˣ, N ≤ ψ.ker ∧ ψ.comp B.subtype = χ := by
  letI : CommGroup (A ⧸ N) := IsCyclic.commGroup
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
  obtain ⟨ψbar, hψbar⟩ := exists_extension (B.map q) χbar
  refine ⟨ψbar.comp q, ?_, ?_⟩
  · intro n hn
    change ψbar (QuotientGroup.mk' N n) = 1
    have hqn : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff _).mpr hn
    rw [hqn, map_one]
  · apply MonoidHom.ext
    intro b
    have h := DFunLike.congr_fun hψbar (f b)
    exact h.trans (hbar b)

end Feit.CyclicCharacterRestriction
