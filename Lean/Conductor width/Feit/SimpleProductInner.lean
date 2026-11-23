import Feit.SimpleProductWreath
import Mathlib.GroupTheory.QuotientGroup.Defs

/-! Literal inner automorphisms and their simple-product coordinates. -/
noncomputable section
namespace Feit

abbrev innerAutomorphisms (G : Type*) [Group G] : Subgroup (MulAut G) :=
  (MulAut.conj : G →* MulAut G).range

instance innerAutomorphisms_normal (G : Type*) [Group G] : (innerAutomorphisms G).Normal where
  conj_mem n hn a := by
    obtain ⟨g,rfl⟩ := hn
    refine ⟨a g, ?_⟩
    ext x
    simp [MulAut.conj_apply, map_mul, map_inv]

/-- The actual quotient by the inner automorphism subgroup. -/
abbrev outerAutomorphismMap (G : Type*) [Group G] :
    MulAut G →* MulAut G ⧸ innerAutomorphisms G := QuotientGroup.mk' (innerAutomorphisms G)

namespace SimpleProductAutomorphisms
variable {S I : Type*} [Group S] [Finite S] [IsSimpleGroup S]
  [DecidableEq I] [Finite I]
  (hna : ∃ x y : S, x*y ≠ y*x)

/-- Product conjugation acts independently in each actual coordinate. -/
theorem conj_mulSingle (x : I → S) (i : I) (s : S) :
    MulAut.conj x (Pi.mulSingle i s) = Pi.mulSingle i (MulAut.conj (x i) s) := by
  funext j
  by_cases hj : j=i
  · subst j; simp [MulAut.conj_apply]
  · simp [MulAut.conj_apply, Pi.mulSingle_eq_of_ne hj]

@[simp] theorem permutation_conj (x : I → S) : permutation hna (MulAut.conj x) = 1 := by
  ext i
  obtain ⟨s,hs⟩ := exists_ne (1 : S)
  have hm := map_mulSingle hna (MulAut.conj x) i s
  rw [conj_mulSingle] at hm
  by_contra hi
  change permutation hna (MulAut.conj x) i ≠ i at hi
  have he := congrFun hm i
  have hn : MulAut.conj (x i) s ≠ 1 := by
    intro h
    exact hs ((MulAut.conj (x i)).injective (h.trans (map_one _).symm))
  exact hn (by simpa only [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (Ne.symm hi)] using he)

include hna in
@[simp] theorem componentAut_conj (x : I → S) (i : I) :
    componentAut (MulAut.conj x) i = MulAut.conj (x i) := by
  ext s
  have h := permutation_apply hna (MulAut.conj x) (Pi.mulSingle i s) i
  rw [permutation_conj] at h
  simpa [MulAut.conj_apply] using h.symm

end SimpleProductAutomorphisms
end Feit
