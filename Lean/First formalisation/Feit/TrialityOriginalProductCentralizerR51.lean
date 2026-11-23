import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Map

/-! The full centralizer of the literal product-dual parameter.
The coordinate maps are the given bijective group homomorphisms. For the
original geometric application they are positive Frobenius/graph maps on
points; this argument neither constructs nor assumes a scheme inverse. -/

namespace Feit.TrialityOriginalProductCentralizerR51

universe u v
variable {X : Type u} {J : Type v} [Group X]

/-- Transport the original full centralizer through each literal coordinate. -/
theorem original_tuple_centralizer
    (alpha : J → X →* X) (hAlpha : ∀ j, Function.Bijective (alpha j)) (s : X) :
    Subgroup.centralizer ({fun j => alpha j s} : Set (J → X)) =
      Subgroup.pi Set.univ
        (fun j => (Subgroup.centralizer ({s} : Set X)).map (alpha j)) := by
  ext x
  constructor
  · intro hx
    apply (Subgroup.mem_pi Set.univ).mpr
    intro j _
    obtain ⟨y, hy⟩ := (hAlpha j).2 (x j)
    refine Subgroup.mem_map.mpr ⟨y, ?_, hy⟩
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    apply (hAlpha j).1
    rw [map_mul, map_mul, hy]
    exact congrFun (Subgroup.mem_centralizer_singleton_iff.mp hx) j
  · intro hx
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    funext j
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp
      ((Subgroup.mem_pi Set.univ).mp hx j (Set.mem_univ j))
    change x j * alpha j s = alpha j s * x j
    calc
      x j * alpha j s = alpha j (y * s) := by rw [map_mul, hyx]
      _ = alpha j (s * y) :=
        congrArg (alpha j) (Subgroup.mem_centralizer_singleton_iff.mp hy)
      _ = alpha j s * x j := by rw [map_mul, hyx]

/-- The original full-centralizer containment gives the product-Levi one. -/
theorem original_tuple_centralizer_le
    (alpha : J → X →* X) (hAlpha : ∀ j, Function.Bijective (alpha j))
    (s : X) (L : Subgroup X)
    (hC : Subgroup.centralizer ({s} : Set X) ≤ L) :
    Subgroup.centralizer ({fun j => alpha j s} : Set (J → X)) ≤
      Subgroup.pi Set.univ (fun j => L.map (alpha j)) := by
  rw [original_tuple_centralizer alpha hAlpha s]
  intro x hx
  apply (Subgroup.mem_pi Set.univ).mpr
  intro j hj
  exact Subgroup.map_mono hC ((Subgroup.mem_pi Set.univ).mp hx j hj)

end Feit.TrialityOriginalProductCentralizerR51
