import Feit.TypeAProductLatticePointsR9

/-! Integral logarithms of finite-order characters on the literal product
sum-zero lattice. The generators are actual coordinate coroots, and each
factor has its own common-constant quotient. -/
noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProductIntegralLogarithmR9
open TypeADiagonalLatticesR8 TypeAProductRootDatumR8
variable (J I : Type*) [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

def insertion (j : J) : Cocharacter I →+ (J→Cocharacter I) where
  toFun y := Pi.single j y
  map_zero' := by ext k; simp [Pi.single_apply]
  map_add' x y := by ext k; by_cases h : j=k <;> simp [Pi.single_apply,h]

theorem expansion (i₀ : I) (y : J→Cocharacter I) :
    (∑j,∑i,(y j).val i • insertion J I j (coroot I i i₀))=y := by
  have he (j : J) :
      (∑i,(y j).val i • insertion J I j (coroot I i i₀))=Pi.single j (y j) := by
    simpa only [map_sum,map_zsmul,insertion,AddMonoidHom.coe_mk,ZeroHom.coe_mk] using
      congrArg (insertion J I j) (coroot_expansion I i₀ (y j))
  simp_rw [he]
  exact Finset.univ_sum_single _

def rootPower (d : ℤ) : ℤ →+ Additive ℂˣ where
  toFun a := Additive.ofMul (SignedComplexRootsR4.root d ^ a)
  map_zero' := by simp
  map_add' a b := by
    apply Additive.toMul.injective
    exact zpow_add _ _ _

theorem rootPower_surjects (d : ℤ) (hd : d≠0) (z : Additive ℂˣ)
    (hz : d • z=0) : ∃a,rootPower d a=z := by
  have hz' : Additive.toMul z ^ d=1 := congrArg Additive.toMul hz
  let u : rootsOfUnity d.natAbs ℂ :=
    ⟨Additive.toMul z,pow_natAbs_eq_one.mpr hz'⟩
  obtain ⟨a,ha⟩ := Subgroup.mem_zpowers_iff.mp
    (SignedComplexRootsR4.rootElement_generates d hd u)
  refine ⟨a,?_⟩
  apply Additive.toMul.injective
  exact congrArg Subtype.val ha

/-- No chosen logarithm is assumed: actual product coroots supply it. -/
theorem integral_logarithm (i₀ : I) (d : ℤ) (hd : d≠0)
    (chi : (J→Cocharacter I)→+Additive ℂˣ)
    (htors : ∀y,d • chi y=0) :
    ∃a : J→Character I,∀y,chi y=rootPower d (productPairing J I a y) := by
  choose k hk using fun j i=>rootPower_surjects d hd
    (chi (insertion J I j (coroot I i i₀))) (htors _)
  let a : J→Character I := fun j=>classOf I (k j)
  have hzero (j : J) : rootPower d (k j i₀)=0 := by
    rw [hk]
    have hzcor : TypeADiagonalLatticesR8.coroot I i₀ i₀=0 :=
      Subtype.ext (sub_self _)
    rw [hzcor,map_zero,map_zero]
  have hgen (j : J) (i : I) :
      chi (insertion J I j (coroot I i i₀))=
        rootPower d (productPairing J I a (insertion J I j (coroot I i i₀))) := by
    change chi (insertion J I j (coroot I i i₀))=
      rootPower d (productPairing J I a (Pi.single j (coroot I i i₀)))
    rw [pair_single_right]
    change chi (insertion J I j (coroot I i i₀))=
      rootPower d (pairing I (classOf I (k j)) (coroot I i i₀))
    rw [pairing_coroot,map_sub,hzero,sub_zero,hk]
  refine ⟨a,?_⟩
  intro y
  rw [←expansion J I i₀ y]
  simp only [map_sum,map_zsmul]
  simp_rw [hgen]

end Feit.TypeAProductIntegralLogarithmR9
