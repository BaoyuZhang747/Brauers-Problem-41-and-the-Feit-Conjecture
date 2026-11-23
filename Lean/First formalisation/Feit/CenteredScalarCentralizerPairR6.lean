import Feit.CenteredScalarFiberCoordinatesR5
import Feit.CenteredUnipotentHeisenbergR2

/-!
The literal pair C_U1(z), U2 intersect C_U1(z) for a nonidentity one-string
scalar, expressed through the actual centered string subfamilies. The original
theta is restricted, and then identified with the product of the original
centered factor theta characters. No radical, eta_H or scalar value is assumed.

Uniform Prop6.2 geometry: uniform_staircases.tex154--162, printed44--45.
Shared eta_H geometry: unequal_staircases.tex282--290, printed41.
Draft prepared under compiler hold; this file is not a passed proof receipt.
-/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace Feit.CenteredScalarCentralizerPairR6
open CenteredJordanSumR2 CenteredLinearScalarCentralizerR5
open CenteredScalarFiberCoordinatesR5 WeightedScalarBlockFiltrationR5
open WeightedZeroGradeBlocksR3 WeightedMatrixFiltrationR2
open WeightedUnipotentSubgroupsR2 WeightedUnipotentThetaInvarianceR2

variable (K : Type) [Field K] {S : Type} [Fintype S] [DecidableEq S]
  (lengths : S → ℕ) (s₀ : S)

abbrev ProductFirst := ∀ a : Weight (color lengths s₀),
  first (K := K) (weights (fiberLengths lengths s₀ a))

def productFiberEquiv (t : ℤ) (ht : 0 < t) :
    (∀ a : Weight (color lengths s₀),
      unitSubgroup K (weights (fiberLengths lengths s₀ a)) t ht) ≃*
        FilteredProduct (color lengths s₀) (weights lengths) K t ht :=
  MulEquiv.piCongrRight (fun a => fiberFiltrationEquiv lengths s₀ K a t ht)

def blockHom : ProductFirst K lengths s₀ →* first (K := K) (weights lengths) :=
  (filteredHom (color lengths s₀) (weights lengths) K 1 (by decide)).comp
    (productFiberEquiv K lengths s₀ 1 (by decide)).toMonoidHom

theorem blockHom_injective : Function.Injective (blockHom K lengths s₀) :=
  (filteredHom_injective (color lengths s₀) (weights lengths) K 1 (by decide)).comp
    (productFiberEquiv K lengths s₀ 1 (by decide)).injective

def blockCentralizerEquiv (x : Kˣ) (hx : x ≠ 1) :
    FilteredProduct (color lengths s₀) (weights lengths) K 1 (by decide) ≃*
      centralizer K lengths s₀ x 1 (by decide) :=
  (MonoidHom.ofInjective
    (filteredHom_injective (color lengths s₀) (weights lengths) K 1 (by decide))).trans
      (MulEquiv.subgroupCongr (first_centralizer_eq_range K lengths s₀ x hx).symm)

def upperEquiv (x : Kˣ) (hx : x ≠ 1) :
    ProductFirst K lengths s₀ ≃* centralizer K lengths s₀ x 1 (by decide) :=
  (productFiberEquiv K lengths s₀ 1 (by decide)).trans
    (blockCentralizerEquiv K lengths s₀ x hx)

@[simp] theorem upperEquiv_val (x : Kˣ) (hx : x ≠ 1) (u : ProductFirst K lengths s₀) :
    (upperEquiv K lengths s₀ x hx u).val = blockHom K lengths s₀ u := rfl

/-- Actual product normal subgroup, initially defined by the original U2 condition. -/
def productNormal : Subgroup (ProductFirst K lengths s₀) :=
  (normalSecond (K := K) (weights lengths)).comap (blockHom K lengths s₀)

instance productNormal_normal : (productNormal K lengths s₀).Normal := by
  unfold productNormal
  infer_instance

/-- Exact component condition, without assuming an abstract normal subgroup match. -/
theorem mem_productNormal_iff (u : ProductFirst K lengths s₀) :
    u ∈ productNormal K lengths s₀ ↔
      ∀ a, u a ∈ normalSecond (K := K) (weights (fiberLengths lengths s₀ a)) := by
  change blockEmbedding (color lengths s₀) K
      (fun a => (fiberFiltrationEquiv lengths s₀ K a 1 (by decide) (u a)).val.val) - 1
        ∈ filtration K (weights lengths) 2 ↔ _
  rw [← map_one (blockEmbedding (color lengths s₀) K), ← map_sub,
    blockEmbedding_filtration_iff]
  apply forall_congr'
  intro a
  change (CenteredSubfamilyCoordinatesR5.unitEquiv lengths
      (fiberPredicate lengths s₀ a) K (u a).val).val - 1
        ∈ filtration K (fiberWeights (color lengths s₀) (weights lengths) a) 2 ↔ _
  exact CenteredSubfamilyCoordinatesR5.unit_mem_iff lengths
    (fiberPredicate lengths s₀ a) K 2 (by decide) (u a).val

/-- The literal U2 intersection inside the literal U1 centralizer. -/
def centralizerNormal (x : Kˣ) : Subgroup (centralizer K lengths s₀ x 1 (by decide)) :=
  (normalSecond (K := K) (weights lengths)).subgroupOf
    (centralizer K lengths s₀ x 1 (by decide))

instance centralizerNormal_normal (x : Kˣ) : (centralizerNormal K lengths s₀ x).Normal := by
  unfold centralizerNormal
  infer_instance

theorem upperEquiv_mem_normal (x : Kˣ) (hx : x ≠ 1) (u : ProductFirst K lengths s₀) :
    upperEquiv K lengths s₀ x hx u ∈ centralizerNormal K lengths s₀ x ↔
      u ∈ productNormal K lengths s₀ := Iff.rfl

def normalEquiv (x : Kˣ) (hx : x ≠ 1) :
    productNormal K lengths s₀ ≃* centralizerNormal K lengths s₀ x :=
  FiniteHeisenbergIsomorphismR3.restriction _ _ (upperEquiv K lengths s₀ x hx)
    (upperEquiv_mem_normal K lengths s₀ x hx)

def normalCoordinate (a : Weight (color lengths s₀)) :
    productNormal K lengths s₀ →*
      normalSecond (K := K) (weights (fiberLengths lengths s₀ a)) where
  toFun u := ⟨u.val a, (mem_productNormal_iff K lengths s₀ u.val).mp u.property a⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def normalInclusion (x : Kˣ) :
    centralizerNormal K lengths s₀ x →* normalSecond (K := K) (weights lengths) where
  toFun u := ⟨u.val.val, u.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable (p : ℕ) [Fact p.Prime] [Finite K] [Algebra (ZMod p) K]

/-- The original theta restricted through the original inclusion. -/
def centralizerTheta (x : Kˣ) : centralizerNormal K lengths s₀ x →* ℂˣ :=
  (CenteredUnipotentHeisenbergR2.theta K lengths p).comp (normalInclusion K lengths s₀ x)

def productTheta : productNormal K lengths s₀ →* ℂˣ :=
  ∏ a : Weight (color lengths s₀),
    (CenteredUnipotentHeisenbergR2.theta K (fiberLengths lengths s₀ a) p).comp
      (normalCoordinate K lengths s₀ a)

theorem normalEquiv_second (x : Kˣ) (hx : x ≠ 1) (u : productNormal K lengths s₀) :
    normalSecondEquiv (weights lengths)
      (normalInclusion K lengths s₀ x (normalEquiv K lengths s₀ x hx u)) =
        filteredHom (color lengths s₀) (weights lengths) K 2 (by decide)
          (fun a => fiberFiltrationEquiv lengths s₀ K a 2 (by decide)
            (normalSecondEquiv (weights (fiberLengths lengths s₀ a))
              (normalCoordinate K lengths s₀ a u))) := by
  apply Subtype.ext
  apply Units.ext
  rfl

/-- Literal original theta equals the product of the genuine centered factor theta. -/
theorem theta_transport (x : Kˣ) (hx : x ≠ 1) (u : productNormal K lengths s₀) :
    centralizerTheta K lengths s₀ p x (normalEquiv K lengths s₀ x hx u) =
      productTheta K lengths s₀ p u := by
  change WeightedUnipotentTraceCharacterR2.theta p (weights lengths)
    (shiftOperator lengths K) (shiftOperator_mem_grade lengths K)
      (normalSecondEquiv (weights lengths)
        (normalInclusion K lengths s₀ x (normalEquiv K lengths s₀ x hx u))) = _
  rw [normalEquiv_second, original_theta_product]
  simp only [productTheta, MonoidHom.finsetProd_apply, MonoidHom.comp_apply]
  apply Finset.prod_congr rfl
  intro a _
  exact fiber_theta lengths s₀ K p a
    (normalSecondEquiv (weights (fiberLengths lengths s₀ a)) (normalCoordinate K lengths s₀ a u))

end Feit.CenteredScalarCentralizerPairR6
