import Feit.TypeA4PairRationalRootSystemR21
import Feit.TypeA4PairRootSignsR21
import Feit.ImportedLinearAlgebraRootSystemBaseR14
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! An actual base of the rational norm-two root pairing. Its support consists
of the same eight integral basis roots. The original sign theorem supplies
both additive-monoid conditions; no simple-base hypothesis is assumed. -/
noncomputable section
open scoped BigOperators
namespace Feit.TypeA4PairRationalRootBaseR21
open Module TypeA4PairGlueLatticeR20 TypeA4PairE8BasisR20
open TypeA4PairE8ReflectionsR20 TypeA4PairGlueReflectionR20
open TypeA4PairRootDatumR21 TypeA4PairRationalRootPairingR21

theorem basisRoot_injective : Function.Injective basisRoot := by
  intro i j h
  exact rootBasis.injective (congrArg Subtype.val h)

def support : Finset Root := by
  classical
  exact Finset.univ.image basisRoot

theorem support_coe : (support : Set Root) = Set.range basisRoot := by
  classical
  simp only [support, Finset.coe_image, Finset.coe_univ, Set.image_univ]

theorem basisRoot_mem_support (i : Fin 8) : basisRoot i ∈ support := by
  change basisRoot i ∈ (support : Set Root)
  rw [support_coe]
  exact ⟨i, rfl⟩

theorem linearIndepOn_root : LinearIndepOn ℚ pairing.root (support : Set Root) := by
  rw [support_coe, linearIndepOn_range_iff basisRoot_injective]
  change LinearIndependent ℚ (fun i => rootQ (basisRoot i))
  simpa only [rootQ_basisRoot] using basis.linearIndependent

theorem simple_coroot_span :
    Submodule.span ℚ (Set.range (fun i => corootQ (basisRoot i))) = ⊤ := by
  apply top_unique
  rw [← basis.dualBasis.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  rw [TypeA4PairRationalRootSystemR21.dualBasis_eq_coroot_sum]
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem linearIndependent_coroot :
    LinearIndependent ℚ (fun i => corootQ (basisRoot i)) := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · exact simple_coroot_span.ge
  · exact (Module.finrank_eq_card_basis basis.dualBasis).symm

theorem linearIndepOn_coroot :
    LinearIndepOn ℚ pairing.coroot (support : Set Root) := by
  rw [support_coe, linearIndepOn_range_iff basisRoot_injective]
  exact linearIndependent_coroot

/-- Nonnegative original integral coordinates give a sum of natural multiples
after any additive map out of the same glued lattice. -/
theorem map_mem_closure_of_nonneg {M : Type*} [AddCommGroup M]
    (f : glued →+ M) (x : glued) (hx : ∀ i, 0 ≤ basisEquiv.symm x i) :
    f x ∈ AddSubmonoid.closure (Set.range (fun i => f (rootBasis i))) := by
  have he : x = ∑ i, basisEquiv.symm x i • rootBasis i := by
    rw [← basisEquiv_sum, basisEquiv.apply_symm_apply]
  rw [he, map_sum]
  apply AddSubmonoid.sum_mem
  intro i _
  rw [map_zsmul]
  have hi := (AddSubmonoid.closure (Set.range (fun j => f (rootBasis j)))).nsmul_mem
    (AddSubmonoid.subset_closure ⟨i, rfl⟩) (basisEquiv.symm x i).toNat
  rw [← natCast_zsmul, Int.toNat_of_nonneg (hx i)] at hi
  exact hi

theorem map_root_mem_or_neg_mem {M : Type*} [AddCommGroup M]
    (f : glued →+ M) (r : Root) :
    f r.val ∈ AddSubmonoid.closure (Set.range (fun i => f (rootBasis i))) ∨
      -f r.val ∈ AddSubmonoid.closure (Set.range (fun i => f (rootBasis i))) := by
  rcases TypeA4PairRootSignsR21.root_coordinates_same_sign r with hp | hn
  · exact Or.inl (map_mem_closure_of_nonneg f r.val hp)
  · right
    have hn' : ∀ i, 0 ≤ basisEquiv.symm (-r.val) i := by
      intro i
      simpa only [map_neg, Pi.neg_apply] using neg_nonneg.mpr (hn i)
    simpa only [map_neg] using map_mem_closure_of_nonneg f (-r.val) hn'

/-- Extend the actual symmetric integer pairing in its first variable. -/
def corootAdd : glued →+ Dual ℚ V where
  toFun x := extend (pairingHom x).toIntLinearMap
  map_zero' := by
    apply basis.ext
    intro i
    change extend (pairingHom 0).toIntLinearMap (basis i) = 0
    rw [extend_basis]
    change (pairingHom 0 (rootBasis i) : ℚ) = 0
    rw [pairingHom_symmetric, map_zero, Int.cast_zero]
  map_add' x y := by
    apply basis.ext
    intro i
    simp only [LinearMap.add_apply, extend_basis]
    change (pairingHom (x + y) (rootBasis i) : ℚ) =
      (pairingHom x (rootBasis i) : ℚ) + (pairingHom y (rootBasis i) : ℚ)
    rw [pairingHom_symmetric (x + y), map_add, Int.cast_add,
      pairingHom_symmetric (rootBasis i) x, pairingHom_symmetric (rootBasis i) y]

theorem corootAdd_root (r : Root) : corootAdd r.val = corootQ r := rfl

theorem root_support_image :
    pairing.root '' (support : Set Root) =
      Set.range (fun i => rootMap (rootBasis i)) := by
  rw [support_coe, ← Set.range_comp]
  rfl

theorem coroot_support_image :
    pairing.coroot '' (support : Set Root) =
      Set.range (fun i => corootAdd (rootBasis i)) := by
  rw [support_coe, ← Set.range_comp]
  rfl

theorem root_mem_or_neg_mem (r : Root) :
    pairing.root r ∈ AddSubmonoid.closure (pairing.root '' (support : Set Root)) ∨
      -pairing.root r ∈ AddSubmonoid.closure (pairing.root '' (support : Set Root)) := by
  rw [root_support_image]
  exact map_root_mem_or_neg_mem rootMap.toAddMonoidHom r

theorem coroot_mem_or_neg_mem (r : Root) :
    pairing.coroot r ∈ AddSubmonoid.closure (pairing.coroot '' (support : Set Root)) ∨
      -pairing.coroot r ∈ AddSubmonoid.closure (pairing.coroot '' (support : Set Root)) := by
  rw [coroot_support_image]
  exact map_root_mem_or_neg_mem corootAdd r

def base : pairing.Base where
  support := support
  linearIndepOn_root := linearIndepOn_root
  linearIndepOn_coroot := linearIndepOn_coroot
  root_mem_or_neg_mem := root_mem_or_neg_mem
  coroot_mem_or_neg_mem := coroot_mem_or_neg_mem

theorem base_support : base.support = support := rfl

end Feit.TypeA4PairRationalRootBaseR21
