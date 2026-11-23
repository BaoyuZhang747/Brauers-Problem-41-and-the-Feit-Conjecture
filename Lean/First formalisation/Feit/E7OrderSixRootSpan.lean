import Feit.E7OrderSixLattice

/-! Identification of the literal rational root span and the three A2 Gram blocks.
This makes the saturation quotient in E7OrderSixLattice exactly the source's
intersection of the E7 coroot lattice with the rational six-root span. -/

noncomputable section
namespace Feit.E7OrderSixLattice
open scoped BigOperators

def rationalCoordinates (x : Lattice) : Fin 7 → ℚ := fun i => x i
def rationalRootSpan : Submodule ℚ (Fin 7 → ℚ) :=
  Submodule.span ℚ (Set.range (fun i => rationalCoordinates (rootVector i)))

def rationalHyperplane : Submodule ℚ (Fin 7 → ℚ) where
  carrier := {x | x 2 = x 4}
  zero_mem' := rfl
  add_mem' hx hy := by simpa using congrArg₂ (· + ·) hx hy
  smul_mem' c x hx := congrArg (c * ·) hx

theorem rationalRootSpan_le : rationalRootSpan ≤ rationalHyperplane := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change (rootVector i 2 : ℚ) = (rootVector i 4 : ℚ)
  fin_cases i <;> decide

theorem mem_rationalRootSpan (x : Fin 7 → ℚ) :
    x ∈ rationalRootSpan ↔ x 2 = x 4 := by
  constructor
  · exact fun hx => rationalRootSpan_le hx
  · intro hx
    let c : Fin 6 → ℚ :=
      ![-x ⟨2, by decide⟩/3,
        x ⟨0, by decide⟩-2*x ⟨2, by decide⟩/3,
        x ⟨1, by decide⟩-2*x ⟨2, by decide⟩/3,
        x ⟨3, by decide⟩-4*x ⟨2, by decide⟩/3,
        x ⟨5, by decide⟩-2*x ⟨2, by decide⟩/3,
        x ⟨6, by decide⟩-x ⟨2, by decide⟩/3]
    have hc : (∑ i, c i • rationalCoordinates (rootVector i)) ∈ rationalRootSpan := by
      apply Submodule.sum_mem
      intro i _
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have he : (∑ i, c i • rationalCoordinates (rootVector i)) = x := by
      change x ⟨2, by decide⟩ = x ⟨4, by decide⟩ at hx
      funext i
      fin_cases i <;>
        norm_num [c, rationalCoordinates, rootVector, affineRoot,
          Fin.sum_univ_succ, Fin.succ] <;> linarith
    exact he ▸ hc

theorem rational_span_intersection (x : Lattice) :
    rationalCoordinates x ∈ rationalRootSpan ↔ x ∈ saturatedLattice := by
  rw [mem_rationalRootSpan]
  change (x 2 : ℚ) = (x 4 : ℚ) ↔ x 2 = x 4
  exact Int.cast_inj

/-- A splitting functional certifies that the source's central vector is primitive. -/
def centralCoordinate : Lattice →+ ℤ where
  toFun x := -x 1
  map_zero' := by simp
  map_add' x y := by simp [add_comm]

theorem centralCoordinate_centralVector : centralCoordinate centralVector = 1 := rfl

theorem centralVector_primitive (n : ℤ) (x : Lattice) (h : n • x = centralVector) :
    IsUnit n := by
  have he := congrArg centralCoordinate h
  rw [map_zsmul, centralCoordinate_centralVector] at he
  change n * centralCoordinate x = 1 at he
  exact ⟨⟨n, centralCoordinate x, he, by simpa [mul_comm] using he⟩, rfl⟩

def a2Blocks : Matrix (Fin 6) (Fin 6) ℤ :=
  !![2,-1,0,0,0,0; -1,2,0,0,0,0; 0,0,2,-1,0,0;
     0,0,-1,2,0,0; 0,0,0,0,2,-1; 0,0,0,0,-1,2]

theorem root_gram (i j : Fin 6) :
    (∑ a, ∑ b, rootVector i a * CartanMatrix.E₇ a b * rootVector j b) = a2Blocks i j := by
  fin_cases i <;> fin_cases j <;> decide

theorem central_orthogonal (i : Fin 6) :
    (∑ a, ∑ b, centralVector a * CartanMatrix.E₇ a b * rootVector i b) = 0 := by
  fin_cases i <;> decide

end Feit.E7OrderSixLattice
