import Feit.CenteredUnitaryScalarCentralizerR6
import Feit.CenteredUnitaryThetaRadicalR3

/-!
The actual U2 intersection inside the actual unitary U1 scalar centralizer,
with its original F-valued trace character. The factor characters are the
original centered subfamily characters. No radical or eta_H is assumed here.
-/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace Feit.CenteredUnitaryScalarPairR6
open CenteredJordanSumR2 CenteredLinearScalarCentralizerR5
open CenteredScalarFiberCoordinatesR5 CenteredUnitaryScalarBlocksR6
open CenteredUnitaryScalarCentralizerR6 CenteredUnitaryScalarCentralizerR3
open CenteredUnitaryCayleyR2 CenteredUnitaryFiltrationR2
open CenteredUnitaryThetaRadicalR3
open WeightedZeroGradeBlocksR3 WeightedScalarBlockFiltrationR5
open WeightedMatrixFiltrationR2

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)

abbrev ProductFirst := ProductFiltered F K hquad lengths s₀ 1 (by decide)

def productNormal : Subgroup (ProductFirst F K hquad lengths s₀) :=
  (normal F K hquad lengths).comap (blockHom F K hquad lengths s₀ 1 (by decide))

instance productNormal_normal : (productNormal F K hquad lengths s₀).Normal := by
  unfold productNormal
  infer_instance

theorem mem_productNormal_iff (u : ProductFirst F K hquad lengths s₀) :
    u ∈ productNormal F K hquad lengths s₀ ↔
      ∀ a, u a ∈ normal F K hquad (fiberLengths lengths s₀ a) := by
  constructor
  · intro h a
    refine ⟨(u a).property.1, ?_⟩
    have he : blocksHom K lengths s₀ ((fun a => (u a).val.val) - 1) ∈
        filtration K (weights lengths) 2 := by
      rw [map_sub, map_one]
      exact h.2
    exact (blocksHom_filtration_iff K lengths s₀ 2 _).mp he a
  · intro h
    refine ⟨(blockHom F K hquad lengths s₀ 1 (by decide) u).property.1, ?_⟩
    have he := (blocksHom_filtration_iff K lengths s₀ 2
      ((fun a => (u a).val.val) - 1)).mpr (fun a => (h a).2)
    rw [map_sub, map_one] at he
    exact he

def centralizerNormal (x : normOneUnits F K hquad) :
    Subgroup (CenteredUnitaryScalarCentralizerR6.centralizer F K hquad lengths s₀ x 1 (by decide)) :=
  (normal F K hquad lengths).subgroupOf
    (CenteredUnitaryScalarCentralizerR6.centralizer F K hquad lengths s₀ x 1 (by decide))

instance centralizerNormal_normal (x : normOneUnits F K hquad) :
    (centralizerNormal F K hquad lengths s₀ x).Normal := by
  unfold centralizerNormal
  infer_instance

def normalEquiv (x : normOneUnits F K hquad) (hx : x ≠ 1) :
    productNormal F K hquad lengths s₀ ≃* centralizerNormal F K hquad lengths s₀ x :=
  FiniteHeisenbergIsomorphismR3.restriction _ _
    (CenteredUnitaryScalarCentralizerR6.centralizerEquiv F K hquad lengths s₀ x hx 1 (by decide))
    (fun _ => Iff.rfl)

def normalCoordinate (a : Weight (color lengths s₀)) :
    productNormal F K hquad lengths s₀ →* normal F K hquad (fiberLengths lengths s₀ a) where
  toFun u := ⟨u.val a, (mem_productNormal_iff F K hquad lengths s₀ u.val).mp u.property a⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def normalInclusion (x : normOneUnits F K hquad) :
    centralizerNormal F K hquad lengths s₀ x →* normal F K hquad lengths where
  toFun u := ⟨u.val.val, u.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem blocksHom_shift :
    blocksHom K lengths s₀ (fun a => shiftOperator (fiberLengths lengths s₀ a) K) =
      shiftOperator lengths K := by
  change blockEmbedding (color lengths s₀) K
    (fun a => fiberMatrixEquiv lengths s₀ K a (shiftOperator (fiberLengths lengths s₀ a) K)) = _
  have he : (fun a => fiberMatrixEquiv lengths s₀ K a (shiftOperator (fiberLengths lengths s₀ a) K)) =
      extract (color lengths s₀) K (shiftOperator lengths K) :=
    funext (fun a => fiber_shift lengths s₀ K a)
  rw [he, blockEmbedding_extract (color lengths s₀) K _ (shift_mem_color_grade K lengths s₀)]

theorem trace_blocksHom (B : Matrices K lengths s₀) :
    Matrix.trace (blocksHom K lengths s₀ B) = ∑ a, Matrix.trace (B a) := by
  change Matrix.trace (blockEmbedding (color lengths s₀) K
    (fun a => fiberMatrixEquiv lengths s₀ K a (B a))) = _
  rw [trace_blockEmbedding]
  apply Finset.sum_congr rfl
  intro a _
  exact CenteredSubfamilyCoordinatesR5.trace lengths (fiberPredicate lengths s₀ a) K (B a)

/-- The original descended base-field scalar is the sum of the factor scalars. -/
theorem normalTrace_transport (x : normOneUnits F K hquad) (hx : x ≠ 1)
    (u : productNormal F K hquad lengths s₀) :
    (normalTraceHom F K hquad lengths
      (normalInclusion F K hquad lengths s₀ x (normalEquiv F K hquad lengths s₀ x hx u))).toAdd =
        ∑ a, (normalTraceHom F K hquad (fiberLengths lengths s₀ a)
          (normalCoordinate F K hquad lengths s₀ a u)).toAdd := by
  apply (algebraMap F K).injective
  rw [map_sum, algebraMap_normalTraceHom]
  simp only [algebraMap_normalTraceHom]
  change Matrix.trace (shiftOperator lengths K *
    (blocksHom K lengths s₀ (fun a => (u.val a).val.val) - 1)) = _
  rw [← blocksHom_shift K lengths s₀, ← map_one (blocksHom K lengths s₀),
    ← map_sub, ← map_mul, trace_blocksHom]
  rfl

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

def centralizerTheta (x : normOneUnits F K hquad) :
    centralizerNormal F K hquad lengths s₀ x →* ℂˣ :=
  (theta F K hquad lengths p).comp (normalInclusion F K hquad lengths s₀ x)

def productTheta : productNormal F K hquad lengths s₀ →* ℂˣ :=
  ∏ a : Weight (color lengths s₀),
    (theta F K hquad (fiberLengths lengths s₀ a) p).comp
      (normalCoordinate F K hquad lengths s₀ a)

/-- Preserve the original theta; there is no extra K/F trace. -/
theorem theta_transport (x : normOneUnits F K hquad) (hx : x ≠ 1)
    (u : productNormal F K hquad lengths s₀) :
    centralizerTheta F K hquad lengths s₀ p x
      (normalEquiv F K hquad lengths s₀ x hx u) =
        productTheta F K hquad lengths s₀ p u := by
  apply Units.ext
  change (theta F K hquad lengths p
    (normalInclusion F K hquad lengths s₀ x (normalEquiv F K hquad lengths s₀ x hx u)) : ℂ) = _
  rw [theta_apply, normalTrace_transport, map_sum]
  simp only [productTheta, MonoidHom.finsetProd_apply, MonoidHom.comp_apply,
    Units.coe_prod, theta_apply]
  have hsum (s : Finset (Weight (color lengths s₀))) (f : Weight (color lengths s₀) → ZMod p) :
      FiniteAdditiveCharacterFieldR2.primeCharacter p (∑ a ∈ s, f a) =
        ∏ a ∈ s, FiniteAdditiveCharacterFieldR2.primeCharacter p (f a) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [ha, AddChar.map_add_eq_mul, ih]
  exact hsum Finset.univ _

end Feit.CenteredUnitaryScalarPairR6
