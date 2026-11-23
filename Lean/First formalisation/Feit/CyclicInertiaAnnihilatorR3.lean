import Feit.CyclicOrdinarySelfTwistsR3
import Feit.ComplementFixedOddExtension
import Feit.LinearCharacters

/-!
# The actual inertia subgroup is the annihilator of actual selftwists

A faithful character of the cyclic quotient by the image of an intermediate
subgroup separates every element outside that subgroup.  Applying this to
the proved ordinary selftwist criterion gives the exact inertia equality.
There is no parameter-label action, field formula or literature premise.
-/

noncomputable section
namespace Feit.CyclicInertiaAnnihilatorR3

open scoped IsMulCommutative

variable {G : Type*} [Group G] [Finite G]
  (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]

/-- Lines on the actual cyclic quotient separate an intermediate subgroup. -/
theorem mem_iff_all_trivial_lines (I : Subgroup G) (hNI : N ≤ I) (g : G) :
    g ∈ I ↔ ∀ ℓ : G ⧸ N →* ℂˣ,
      (ℓ.comp (QuotientGroup.mk' N)).comp I.subtype = 1 →
      ℓ (QuotientGroup.mk' N g) = 1 := by
  constructor
  · intro hg ℓ hℓ
    exact congrArg (fun f : I →* ℂˣ => f ⟨g, hg⟩) hℓ
  · intro hg
    let J := I.map (QuotientGroup.mk' N)
    let : J.Normal := Subgroup.normal_of_isMulCommutative J
    let : IsCyclic ((G ⧸ N) ⧸ J) :=
      isCyclic_of_surjective (QuotientGroup.mk' J) (QuotientGroup.mk'_surjective J)
    obtain ⟨μ, hμ⟩ := exists_faithful_linearCharacter (G := (G ⧸ N) ⧸ J)
    let ℓ := μ.comp (QuotientGroup.mk' J)
    have hℓ : (ℓ.comp (QuotientGroup.mk' N)).comp I.subtype = 1 := by
      apply MonoidHom.ext
      intro i
      change μ (QuotientGroup.mk' J (QuotientGroup.mk' N (i : G))) = 1
      rw [show QuotientGroup.mk' J (QuotientGroup.mk' N (i : G)) = 1 from
        (QuotientGroup.eq_one_iff _).mpr ⟨i, i.property, rfl⟩, map_one]
    have hj : QuotientGroup.mk' N g ∈ J := by
      have heq : QuotientGroup.mk' J (QuotientGroup.mk' N g) = 1 :=
        hμ ((hg ℓ hℓ).trans (map_one μ).symm)
      exact (QuotientGroup.eq_one_iff _).mp heq
    have hm : g ∈ J.comap (QuotientGroup.mk' N) := hj
    have he : J.comap (QuotientGroup.mk' N) = I := by
      change (I.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = I
      rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hNI]
    rwa [he] at hm

variable (χ : Irr G) (θ : Irr N)

/-- Every element is in actual constituent inertia exactly when all actual
quotient-linear selftwists vanish on it. -/
theorem mem_inertia_iff (hAbove : Irr.LiesAbove N.subtype θ χ) (g : G) :
    g ∈ CyclicOrdinarySelfTwistsR3.inertia N θ ↔
      ∀ ℓ : G ⧸ N →* ℂˣ,
        χ.twist (ℓ.comp (QuotientGroup.mk' N)) = χ →
          ℓ (QuotientGroup.mk' N g) = 1 := by
  rw [mem_iff_all_trivial_lines N (CyclicOrdinarySelfTwistsR3.inertia N θ)
    (NormalRepresentationInertia.normal_le_inertia N θ.realization.representation)]
  simp only [CyclicOrdinarySelfTwistsR3.quotient_twist_eq_iff N χ θ hAbove]

/-- The same statement as an equality of genuine subgroups, with the full
actual quotient-character family in the intersection. -/
theorem inertia_eq_iInf_selftwist_kernels (hAbove : Irr.LiesAbove N.subtype θ χ) :
    CyclicOrdinarySelfTwistsR3.inertia N θ =
      ⨅ ℓ : {ℓ : G ⧸ N →* ℂˣ // χ.twist (ℓ.comp (QuotientGroup.mk' N)) = χ},
        (ℓ.val.comp (QuotientGroup.mk' N)).ker := by
  ext g
  simp only [Subgroup.mem_iInf, MonoidHom.mem_ker, MonoidHom.comp_apply]
  rw [mem_inertia_iff N χ θ hAbove]
  exact ⟨fun h ℓ => h ℓ.val ℓ.property, fun h ℓ hℓ => h ⟨ℓ, hℓ⟩⟩

end Feit.CyclicInertiaAnnihilatorR3

