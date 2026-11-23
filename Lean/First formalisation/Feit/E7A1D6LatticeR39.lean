import Feit.E7OrderSixCoweight

/-! The literal A1 x D6 calculation for the node-one involution in odd E7.
The imported rational Cartan lattice is general E7 data; its historical
order-six subsystem is not used. These are lattice and character-evaluation
deductions, not an algebraic-centralizer or rational-points theorem. -/

noncomputable section
namespace Feit.E7A1D6LatticeR39
open Feit.E7OrderSixLattice
open scoped BigOperators

/-- The seven simple roots are alpha0, alpha7, alpha6, alpha5, alpha4, alpha2, alpha3. -/
def subsystemMap : Lattice →+ Lattice where
  toFun x := ![-2*x 0, -2*x 0+x 5, -3*x 0+x 6, -4*x 0+x 4,
    -3*x 0+x 3, -2*x 0+x 2, -x 0+x 1]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring

/-- Reduction of the original alpha1 coefficient modulo two. -/
def firstParity : Lattice →+ ZMod 2 where
  toFun x := x 0
  map_zero' := by simp
  map_add' x y := by simp

private theorem subsystem_range (x : Lattice) :
    x ∈ subsystemMap.range ↔ (2 : ℤ) ∣ x 0 := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨-c 0, by simp [subsystemMap]⟩
  · rintro ⟨k, hk⟩
    refine ⟨![-k, x 6-k, x 5-2*k, x 4-3*k, x 3-4*k,
      x 1-2*k, x 2-3*k], ?_⟩
    funext i
    fin_cases i <;> simp [subsystemMap] <;> omega

/-- The actual subsystem root lattice has index two in the E7 root lattice. -/
theorem subsystem_index_two : subsystemMap.range.index = 2 := by
  have hk : subsystemMap.range = firstParity.ker := by
    ext x
    rw [subsystem_range]
    change (2 : ℤ) ∣ x 0 ↔ (x 0 : ZMod 2) = 0
    simpa only [Nat.cast_ofNat] using (ZMod.intCast_zmod_eq_zero_iff_dvd (x 0) 2).symm
  have hs : Function.Surjective firstParity := by
    intro a
    exact ⟨![(a.val : ℤ),0,0,0,0,0,0], by simp [firstParity]⟩
  rw [hk, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hs]
  simp

/-- Cartan pairings in the ordered subsystem fundamental-weight coordinates. -/
def restriction : Lattice →+ Lattice where
  toFun x := ![-x 0, 2*x 6-x 5, 2*x 5-x 4-x 6, 2*x 4-x 3-x 5,
    2*x 3-x 1-x 2-x 4, 2*x 1-x 3, 2*x 2-x 0-x 3]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring

/-- The same restriction on rational simple-root coordinates. -/
def rationalRestriction (x : RationalSpace) : RationalSpace :=
  ![-x 0, 2*x 6-x 5, 2*x 5-x 4-x 6, 2*x 4-x 3-x 5,
    2*x 3-x 1-x 2-x 4, 2*x 1-x 3, 2*x 2-x 0-x 3]

/-- The formulas are the actual E7 Cartan pairings with alpha0 and the six D6 roots. -/
theorem restriction_is_cartan_pairing (x : RationalSpace) :
    rationalRestriction x =
      ![-∑ j, ((-affineRoot j : ℤ) : ℚ) * cartanPairing x j,
        cartanPairing x 6, cartanPairing x 5, cartanPairing x 4,
        cartanPairing x 3, cartanPairing x 1, cartanPairing x 2] := by
  funext i
  fin_cases i <;> norm_num [rationalRestriction, affineRoot, cartanPairing,
    CartanMatrix.E₇, Fin.sum_univ_succ, Fin.succ, Fin.ofNat, Matrix.cons_val_zero', Matrix.cons_val_succ', Fin.ext_iff] <;> (try dsimp only [Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go, Fin.ofNat]) <;> norm_num <;> ring1!

/-- Integral and rational restriction are the same coordinate map. -/
theorem restriction_integral (x : Lattice) :
    rationalRestriction (integralEmbedding x) = integralEmbedding (restriction x) := by
  funext i
  fin_cases i <;> simp [rationalRestriction, integralEmbedding, rationalCoordinates,
    restriction, Int.cast_sub, Int.cast_mul]

/-- The literal A1 and Bourbaki D6 Cartan blocks in the manuscript order. -/
def subsystemCartan : Matrix (Fin 7) (Fin 7) ℤ :=
  !![2,0,0,0,0,0,0;
     0,2,-1,0,0,0,0;
     0,-1,2,-1,0,0,0;
     0,0,-1,2,-1,0,0;
     0,0,0,-1,2,-1,-1;
     0,0,0,0,-1,2,0;
     0,0,0,0,-1,0,2]

/-- These literal columns are the Cartan matrix of the actual subsystem roots. -/
theorem subsystem_pairings (i j : Fin 7) :
    restriction (subsystemMap (Pi.single j 1)) i = subsystemCartan i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- The six-root block has the stated D6 numbering. -/
theorem subsystem_d6_block (i j : Fin 6) :
    subsystemCartan i.succ j.succ = CartanMatrix.D 6 i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- The already proved E7 determinant and the literal subsystem determinant are 2 and 8. -/
theorem cartan_determinants :
    Feit.E7CoordinateLattice.coordinateCartan.det = 2 ∧ subsystemCartan.det = 8 := by
  refine ⟨Feit.E7CoordinateLattice.coordinateCartan_det, ?_⟩
  simp only [subsystemCartan, norm_det]

/-- The original minuscule seventh weight in E7 simple-root coordinates. -/
def omegaSeven : RationalSpace := ![1,3/2,2,3,5/2,2,3/2]

/-- The A1 fundamental weight, with alpha0 equal to the negative highest root. -/
def omegaA : RationalSpace := ![-1,-1,-3/2,-2,-3/2,-1,-1/2]

/-- The D6 vector weight (node d1). -/
def omegaVector : RationalSpace := ![0,1/2,1/2,1,1,1,1]

/-- The D6 half-spin weight at the manuscript node d6. -/
def omegaSpin : RationalSpace := ![0,1,3/2,2,3/2,1,1/2]

/-- Same highest root, minuscule weight, and the two displayed restriction identities. -/
theorem original_weight_coordinates :
    cartanPairing (integralEmbedding (-affineRoot)) =
      integralEmbedding (Pi.single 0 1) ∧
    cartanPairing omegaSeven = integralEmbedding (Pi.single 6 1) ∧
    rationalRestriction omegaA = Pi.single 0 1 ∧
    rationalRestriction omegaVector = Pi.single 1 1 ∧
    rationalRestriction omegaSpin = Pi.single 6 1 ∧
    integralEmbedding (Pi.single 0 1) = -omegaA-omegaSpin ∧
    omegaSeven = -omegaA+omegaVector ∧
    rationalRestriction omegaSeven = -Pi.single 0 1+Pi.single 1 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals funext i; fin_cases i
  all_goals norm_num [cartanPairing, integralEmbedding, rationalCoordinates, affineRoot, CartanMatrix.E₇, Fin.sum_univ_succ, Fin.succ, rationalRestriction, omegaSeven, omegaA, omegaVector, omegaSpin, Pi.single_apply, Fin.ofNat, Matrix.cons_val_zero', Matrix.cons_val_succ', Fin.ext_iff]
  all_goals try dsimp only [Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go, Fin.ofNat]
  all_goals norm_num

/-- The full E7 weight lattice is generated by its root lattice and this SAME omega7. -/
theorem weight_lattice_generation (x : RationalSpace) :
    x ∈ coweightLattice ↔ ∃ z : Lattice, ∃ n : ℤ,
      x = integralEmbedding z + n • omegaSeven := by
  have hw : omegaSeven ∈ coweightLattice :=
    ⟨Pi.single 6 1, original_weight_coordinates.2.1.symm⟩
  have hh : halfCentral = integralEmbedding ![1,1,2,2,1,1,1] - omegaSeven := by
    funext i
    fin_cases i <;> norm_num [halfCentral, centralVector, integralEmbedding,
      rationalCoordinates, omegaSeven]
  constructor
  · intro hx
    obtain ⟨z,n,rfl⟩ := (coweight_decomposition x).mp hx
    refine ⟨z + n • ![1,1,2,2,1,1,1], -n, ?_⟩
    rw [hh, map_add, map_zsmul, smul_sub, neg_smul]
    abel
  · rintro ⟨z,n,rfl⟩
    exact coweightLattice.add_mem (integral_le_coweight ⟨z,rfl⟩)
      (coweightLattice.zsmul_mem hw n)

/-- The central order-two class has a nonzero alpha7 coordinate modulo two. -/
theorem twice_omegaSeven_last_odd :
    (2 : ℤ) • omegaSeven = integralEmbedding ![2,3,4,6,5,4,3] ∧
    ((3 : ℤ) : ZMod 2) ≠ 0 := by
  constructor
  · funext i
    fin_cases i <;> norm_num [omegaSeven, integralEmbedding, rationalCoordinates]
  · decide

/-- A central character of the subsystem annihilates the E7 root lattice exactly
when a=h(c), and its full weight lattice exactly when a=h(c)=v(c).
Additive notation applies to the multiplicative unit group via `Additive`. -/
theorem central_kernel_conditions {B : Type*} [AddCommGroup B]
    (chi : Lattice →+ B)
    (hcentral : ∀ j : Fin 7, chi (fun i => subsystemCartan i j) = 0) :
    ((∀ j : Fin 7, chi (restriction (Pi.single j 1)) = 0) ↔
      chi (Pi.single 0 1) = chi (Pi.single 6 1)) ∧
    (((∀ j : Fin 7, chi (restriction (Pi.single j 1)) = 0) ∧
      chi (-Pi.single 0 1 + Pi.single 1 1) = 0) ↔
      chi (Pi.single 0 1) = chi (Pi.single 6 1) ∧
      chi (Pi.single 0 1) = chi (Pi.single 1 1)) := by
  have hcol : (fun i => subsystemCartan i 0) =
      (Pi.single 0 1 + Pi.single 0 1 : Lattice) := by decide
  have ha : chi (Pi.single 0 1) + chi (Pi.single 0 1) = 0 := by
    simpa only [hcol, map_add] using hcentral 0
  have hn : -chi (Pi.single 0 1) = chi (Pi.single 0 1) :=
    neg_eq_of_add_eq_zero_right ha
  have hfirst : restriction (Pi.single 0 1) =
      (-Pi.single 0 1 - Pi.single 6 1 : Lattice) := by decide
  have hrest (j : Fin 7) (hj : j ≠ 0) :
      restriction (Pi.single j 1) =
        fun i => subsystemCartan i (![0,5,6,4,3,2,1] j) := by
    fin_cases j <;> first | exact (hj rfl).elim | decide
  have hroot : (∀ j : Fin 7, chi (restriction (Pi.single j 1)) = 0) ↔
      chi (Pi.single 0 1) = chi (Pi.single 6 1) := by
    constructor
    · intro h
      simpa only [hfirst, map_sub, map_neg, hn, sub_eq_zero] using h 0
    · intro h j
      by_cases hj : j = 0
      · subst j
        simpa only [hfirst, map_sub, map_neg, hn, sub_eq_zero] using h
      · rw [hrest j hj]
        exact hcentral _
  refine ⟨hroot, ?_⟩
  rw [hroot]
  simp only [map_add, map_neg, neg_add_eq_zero]

end Feit.E7A1D6LatticeR39
