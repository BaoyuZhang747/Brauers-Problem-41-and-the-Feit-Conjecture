import Feit.E7OrderSixRootSpan

/-! The actual dual lattice for the checked E7 Cartan form, in rational
simple-coroot coordinates. It is derived from integral pairings, not supplied
as a lattice with the desired index. -/

noncomputable section
namespace Feit.E7OrderSixLattice
open scoped BigOperators

abbrev RationalSpace := Fin 7 → ℚ

def integralEmbedding : Lattice →+ RationalSpace where
  toFun := rationalCoordinates
  map_zero' := by ext; simp [rationalCoordinates]
  map_add' x y := by ext; simp [rationalCoordinates]

theorem integralEmbedding_injective : Function.Injective integralEmbedding := by
  intro x y h
  funext i
  exact Int.cast_injective (congrFun h i)

def integralLattice : AddSubgroup RationalSpace := integralEmbedding.range

def cartanPairing : RationalSpace →+ RationalSpace where
  toFun x i := ∑ j, (CartanMatrix.E₇ i j : ℚ) * x j
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add, Finset.sum_add_distrib]

/-- Integral pairings with all seven simple roots, hence with their full lattice. -/
def coweightLattice : AddSubgroup RationalSpace := integralLattice.comap cartanPairing

def halfCentral : RationalSpace := (1/2 : ℚ) • rationalCoordinates centralVector

theorem twice_halfCentral : (2 : ℤ) • halfCentral = integralEmbedding centralVector := by
  ext i
  simp [halfCentral, integralEmbedding, rationalCoordinates]

theorem cartanPairing_integer (x : Lattice) :
    cartanPairing (integralEmbedding x) =
      integralEmbedding (fun i => ∑ j, CartanMatrix.E₇ i j * x j) := by
  ext i
  simp [cartanPairing, integralEmbedding, rationalCoordinates]

theorem integral_le_coweight : integralLattice ≤ coweightLattice := by
  rintro x ⟨y, rfl⟩
  exact ⟨_, (cartanPairing_integer y).symm⟩

theorem cartanPairing_halfCentral :
    cartanPairing halfCentral = integralEmbedding ![0,0,1,0,-1,0,0] := by
  ext i
  fin_cases i <;> norm_num [cartanPairing, halfCentral, rationalCoordinates,
    centralVector, integralEmbedding, CartanMatrix.E₇, Fin.sum_univ_succ, Fin.succ]

theorem halfCentral_mem : halfCentral ∈ coweightLattice :=
  ⟨_, cartanPairing_halfCentral.symm⟩

/-- The integral part of the inverse Cartan matrix after removing the v/2 column. -/
def integralReconstruction (y : Lattice) : Lattice :=
  ![2*y 0+2*y 1+3*y 2+4*y 3+3*y 4+2*y 5+y 6,
    2*y 0+4*y 1+4*y 2+6*y 3+5*y 4+3*y 5+2*y 6,
    3*y 0+4*y 1+6*y 2+8*y 3+6*y 4+4*y 5+2*y 6,
    4*y 0+7*y 1+8*y 2+12*y 3+10*y 4+6*y 5+4*y 6,
    3*y 0+6*y 1+6*y 2+9*y 3+9*y 4+5*y 5+4*y 6,
    2*y 0+4*y 1+4*y 2+6*y 3+6*y 4+4*y 5+3*y 6,
    y 0+2*y 1+2*y 2+3*y 3+3*y 4+2*y 5+2*y 6]

theorem cartan_inverse_decomposition (x : RationalSpace) (y : Lattice)
    (h : cartanPairing x = integralEmbedding y) :
    x = integralEmbedding (integralReconstruction y) + (y 1+y 4+y 6) • halfCentral := by
  have hi (i : Fin 7) := congrFun h i
  have h0 := hi ⟨0, by decide⟩
  have h1 := hi ⟨1, by decide⟩
  have h2 := hi ⟨2, by decide⟩
  have h3 := hi ⟨3, by decide⟩
  have h4 := hi ⟨4, by decide⟩
  have h5 := hi ⟨5, by decide⟩
  have h6 := hi ⟨6, by decide⟩
  norm_num [cartanPairing, integralEmbedding, rationalCoordinates, CartanMatrix.E₇,
    Fin.sum_univ_succ, Fin.succ] at h0 h1 h2 h3 h4 h5 h6
  change 2*x 0 + -x 2 = (y 0 : ℚ) at h0
  change 2*x 1 + -x 3 = (y 1 : ℚ) at h1
  change -x 0 + (2*x 2 + -x 3) = (y 2 : ℚ) at h2
  change -x 1 + (-x 2 + (2*x 3 + -x 4)) = (y 3 : ℚ) at h3
  change -x 3 + (2*x 4 + -x 5) = (y 4 : ℚ) at h4
  change -x 4 + (2*x 5 + -x 6) = (y 5 : ℚ) at h5
  change -x 5 + 2*x 6 = (y 6 : ℚ) at h6
  funext i
  fin_cases i
  all_goals norm_num [integralEmbedding, rationalCoordinates, integralReconstruction,
    halfCentral, centralVector]
  all_goals first | change x 0 = _ | change x 1 = _ | change x 2 = _ |
    change x 3 = _ | change x 4 = _ | change x 5 = _ | change x 6 = _
  all_goals linarith

theorem coweight_decomposition (x : RationalSpace) :
    x ∈ coweightLattice ↔ ∃ z : Lattice, ∃ n : ℤ,
      x = integralEmbedding z + n • halfCentral := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨integralReconstruction y, y 1+y 4+y 6, cartan_inverse_decomposition x y hy.symm⟩
  · rintro ⟨z,n,rfl⟩
    exact coweightLattice.add_mem (integral_le_coweight ⟨z,rfl⟩)
      (coweightLattice.zsmul_mem halfCentral_mem n)

theorem coweight_eq_enlargement :
    coweightLattice = integralLattice ⊔ AddSubgroup.zmultiples halfCentral := by
  ext x
  rw [coweight_decomposition, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨z,n,rfl⟩
    exact ⟨integralEmbedding z, ⟨z,rfl⟩, n • halfCentral,
      AddSubgroup.mem_zmultiples_iff.mpr ⟨n,rfl⟩, rfl⟩
  · rintro ⟨z,⟨w,rfl⟩,t,⟨n,rfl⟩,h⟩
    exact ⟨w,n,h.symm⟩

theorem half_multiple_integral_iff (n : ℤ) :
    n • halfCentral ∈ integralLattice ↔ (2 : ℤ) ∣ n := by
  constructor
  · rintro ⟨z,hz⟩
    have h1 := congrFun hz (1 : Fin 7)
    norm_num [integralEmbedding, rationalCoordinates, halfCentral, centralVector] at h1
    refine ⟨-z 1, ?_⟩
    have : (n : ℚ) = 2 * (-z 1 : ℤ) := by push_cast; linarith
    exact_mod_cast this
  · rintro ⟨k,rfl⟩
    refine ⟨k • centralVector, ?_⟩
    rw [map_zsmul, mul_smul, smul_comm, twice_halfCentral]

end Feit.E7OrderSixLattice
