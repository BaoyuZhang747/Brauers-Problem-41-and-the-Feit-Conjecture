import Feit.ComponentWreathInner
import Feit.WreathStabilizerImage

/-! Inner containment and nilpotent outer image of the actual component point stabilizer. -/
noncomputable section
namespace Feit.ComponentWreathEmbedding
open Feit.PermutationWreathProduct Feit.UniversalProductCoordinates

universe u
variable {S T I N : Type u} [Group S] [Finite S] [IsSimpleGroup S] [Group T] [Group N]
  [Fintype I] [DecidableEq I]
  (C : UniversalPerfectCentralCover T S) (hna : ∃ x y : S, x*y ≠ y*x)
  (F : (I → T) →* N) (hF : Function.Surjective F)
  (φ : N →* (I → S)) (hc : φ.ker ≤ Subgroup.center N)
  (hcompat : φ.comp F = productProjection C)
  (A : Subgroup (MulAut N)) (hA : ∀ n : N, MulAut.conj n ∈ A) (i₀ : I)

local notation "w" => restrictedWreath C hna F φ hc hcompat A

/-- The actual inner subgroup of A, obtained by inclusion into Aut(N). -/
abbrev innerSubgroup : Subgroup A := (innerAutomorphisms N).subgroupOf A

include hF in
/-- Original inner automorphisms fix every coordinate. -/
theorem inner_le_pointStabilizer : innerSubgroup A ≤ pointStabilizer w i₀ := by
  intro a ha
  obtain ⟨n,hn⟩ := ha
  change MulAut.conj n = (a : MulAut N) at hn
  change (wreathHom C hna F φ hc hcompat (a : MulAut N)).right i₀ = i₀
  rw [← hn, wreathHom_conj_right C hna F hF φ hc hcompat]
  rfl

include hF in
/-- Each coordinate of an original inner action is an actual cover inner automorphism. -/
theorem inner_component_mem (a : A) (ha : a ∈ innerSubgroup A) (i : I) :
    (w a).left i ∈ innerAutomorphisms T := by
  obtain ⟨n,hn⟩ := ha
  change MulAut.conj n = (a : MulAut N) at hn
  obtain ⟨t,ht⟩ := hF n
  refine ⟨t i, ?_⟩
  change MulAut.conj (t i) = (wreathHom C hna F φ hc hcompat (a : MulAut N)).left i
  rw [← hn, ← ht, wreathHom_conj_image]
  rfl

include hA in
/-- The first-coordinate image contains every inner automorphism of the cover. -/
theorem inner_le_coordinateImage : innerAutomorphisms T ≤ coordinateImage w i₀ := by
  intro b hb
  obtain ⟨t,rfl⟩ := hb
  let z : I → T := Pi.mulSingle i₀ t
  let a : A := ⟨MulAut.conj (F z), hA (F z)⟩
  have ha : a ∈ pointStabilizer w i₀ := by
    change (wreathHom C hna F φ hc hcompat (MulAut.conj (F z))).right i₀ = i₀
    rw [wreathHom_conj_image]
    rfl
  refine ⟨⟨a,ha⟩, ?_⟩
  change (wreathHom C hna F φ hc hcompat (MulAut.conj (F z))).left i₀ = MulAut.conj t
  rw [wreathHom_conj_image]
  change MulAut.conj (z i₀) = MulAut.conj t
  simp [z]

/-- The actual outer image of this coordinate subgroup. -/
abbrev outerImage : Subgroup (MulAut T ⧸ innerAutomorphisms T) :=
  quotientCoordinateImage w i₀ (outerAutomorphismMap T)

include hF in
/-- Nilpotence descends from A modulo its actual inner subgroup. -/
theorem outerImage_nilpotent [Group.IsNilpotent (A ⧸ innerSubgroup A)] :
    Group.IsNilpotent (outerImage C hna F φ hc hcompat A i₀) := by
  apply quotientCoordinateImage_nilpotent_of_normal_le w i₀ (innerSubgroup A)
    (inner_le_pointStabilizer C hna F hF φ hc hcompat A i₀) (outerAutomorphismMap T)
  intro n
  apply (QuotientGroup.eq_one_iff _).mpr
  exact inner_component_mem C hna F hF φ hc hcompat A n.val n.property i₀

include hA in
/-- Its full outer-quotient preimage is exactly the concrete coordinate image. -/
theorem outerImage_preimage :
    (outerImage C hna F φ hc hcompat A i₀).comap (outerAutomorphismMap T) = coordinateImage w i₀ := by
  apply quotientCoordinateImage_comap w i₀ (outerAutomorphismMap T)
  change (QuotientGroup.mk' (innerAutomorphisms T)).ker ≤ coordinateImage w i₀
  rw [QuotientGroup.ker_mk']
  exact inner_le_coordinateImage C hna F φ hc hcompat A hA i₀

end Feit.ComponentWreathEmbedding
