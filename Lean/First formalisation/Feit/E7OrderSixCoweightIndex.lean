import Feit.E7OrderSixCoweight

/-! Explicit parity and the index-two coweight enlargement. -/
noncomputable section
namespace Feit.E7OrderSixLattice

def integralEquiv : Lattice ≃+ integralLattice :=
  AddEquiv.ofBijective integralEmbedding.rangeRestrict
    ⟨fun _ _ h => integralEmbedding_injective (congrArg Subtype.val h),
      integralEmbedding.rangeRestrict_surjective⟩

def integralPairing : coweightLattice →+ integralLattice where
  toFun x := ⟨cartanPairing x.1, x.2⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

def weightCoordinates : coweightLattice →+ Lattice :=
  integralEquiv.symm.toAddMonoidHom.comp integralPairing

theorem weightCoordinates_spec (x : coweightLattice) :
    integralEmbedding (weightCoordinates x) = cartanPairing x.1 := by
  exact congrArg Subtype.val (integralEquiv.apply_symm_apply (integralPairing x))

def corootInCoweight : Lattice →+ coweightLattice where
  toFun x := ⟨integralEmbedding x, integral_le_coweight ⟨x,rfl⟩⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

def halfCoweight : coweightLattice := ⟨halfCentral, halfCentral_mem⟩

theorem weightCoordinates_half :
    weightCoordinates halfCoweight = ![0,0,1,0,-1,0,0] := by
  apply integralEmbedding_injective
  exact (weightCoordinates_spec halfCoweight).trans cartanPairing_halfCentral

theorem weightCoordinates_integer (x : Lattice) :
    weightCoordinates (corootInCoweight x) =
      fun i => ∑ j, CartanMatrix.E₇ i j * x j := by
  apply integralEmbedding_injective
  exact (weightCoordinates_spec (corootInCoweight x)).trans (cartanPairing_integer x)

def weightParity : coweightLattice →+ ZMod 2 where
  toFun x := (weightCoordinates x 1 + weightCoordinates x 4 + weightCoordinates x 6 : ℤ)
  map_zero' := by simp
  map_add' x y := by simp; ring

theorem weightParity_half : weightParity halfCoweight = 1 := by
  simp only [weightParity, AddMonoidHom.coe_mk, ZeroHom.coe_mk, weightCoordinates_half]
  decide

theorem weightParity_integer (x : Lattice) : weightParity (corootInCoweight x) = 0 := by
  change ((weightCoordinates (corootInCoweight x) 1 +
    weightCoordinates (corootInCoweight x) 4 +
    weightCoordinates (corootInCoweight x) 6 : ℤ) : ZMod 2) = 0
  rw [weightCoordinates_integer]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr
  refine ⟨x 1+x 4+x 6-x 3-x 5, ?_⟩
  change (∑ j, CartanMatrix.E₇ ⟨1, by decide⟩ j * x j) +
    (∑ j, CartanMatrix.E₇ ⟨4, by decide⟩ j * x j) +
    (∑ j, CartanMatrix.E₇ ⟨6, by decide⟩ j * x j) =
    2*(x 1+x 4+x 6-x 3-x 5)
  norm_num [CartanMatrix.E₇, Fin.sum_univ_succ, Fin.succ]
  change 2*x 1 + -x 3 + (-x 3 + (2*x 4 + -x 5)) + (-x 5+2*x 6) =
    2*(x 1+x 4+x 6-x 3-x 5)
  ring

theorem weightParity_surjective : Function.Surjective weightParity := by
  intro a
  fin_cases a
  · exact ⟨0, map_zero _⟩
  · exact ⟨halfCoweight, weightParity_half⟩

theorem coroot_range_eq_kernel : corootInCoweight.range = weightParity.ker := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact weightParity_integer z
  · intro hx
    let y := weightCoordinates x
    have hn : (2 : ℤ) ∣ y 1+y 4+y 6 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hx
    have he := cartan_inverse_decomposition x.1 y (weightCoordinates_spec x).symm
    obtain ⟨z,hz⟩ := (half_multiple_integral_iff _).mpr hn
    refine ⟨integralReconstruction y + z, ?_⟩
    apply Subtype.ext
    change integralEmbedding _ = x.1
    rw [map_add, hz]
    exact he.symm

def coweightQuotientEquiv :
    coweightLattice ⧸ corootInCoweight.range ≃+ ZMod 2 :=
  (QuotientAddGroup.quotientAddEquivOfEq coroot_range_eq_kernel).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective weightParity weightParity_surjective)

theorem coweight_index_two : corootInCoweight.range.index = 2 := by
  rw [coroot_range_eq_kernel, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.mpr weightParity_surjective]
  simp

theorem halfCoweight_primitive (n : ℤ) (x : coweightLattice) (h : n • x = halfCoweight) :
    IsUnit n := by
  have he := congrArg (fun y : coweightLattice => weightCoordinates y 2) h
  rw [map_zsmul, weightCoordinates_half] at he
  change n * weightCoordinates x 2 = 1 at he
  exact ⟨⟨n, weightCoordinates x 2, he, by simpa [mul_comm] using he⟩, rfl⟩

end Feit.E7OrderSixLattice
