import Feit.ConductorWidthUnitaryDetSplit
import Feit.ConductorWidthUnitaryCentralAny
import Feit.ConductorWidthCentralHom
import Feit.ConductorWidthParityDet

/-! Actual central projector blocks give the determinant on the full space
and on the parity-plus fill. The blocks and their completeness are proved
from the genuine coefficient expansion, rather than supplied as a table. -/

noncomputable section
open scoped Classical BigOperators IsMulCommutative
namespace Feit.ConductorWidthUnitaryCBlocks
open Representation IsotypicStabilizerTraceR2 ConductorWidthCentralHom
open ConductorWidthCentralComponent ConductorWidthUnitaryCentralAny
open ConductorWidthUnitaryDetSplit ConductorWidthWeil

variable {G H V : Type} [Group G] [Finite G] [Group H] [Finite H] [IsMulCommutative H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (R : Representation ℂ G V) (f : H →* G) (hf : Function.Injective f)
  (hc : f.range ≤ Subgroup.center G)
local instance centralBlocksIrrFinite : Fintype (Irr H) := Fintype.ofFinite _

abbrev Block (η : Irr H) := space R f.range (imageIrr f hf η)

def blockRep (η : Irr H) : Representation ℂ G (Block R f hf η) :=
  component R f.range hc (imageIrr f hf η)

def blockInc (η : Irr H) : IntertwiningMap (blockRep R f hf hc η) R :=
  inclusion R f.range hc (imageIrr f hf η)

def blockProj (η : Irr H) : IntertwiningMap R (blockRep R f hf hc η) :=
  projection R f.range hc (imageIrr f hf η)

theorem block_self (η : Irr H) (v : Block R f hf η) :
    blockProj R f hf hc η (blockInc R f hf hc η v) = v :=
  projection_inclusion _ _ _ _ v

theorem block_orthogonal (η ξ : Irr H) (hne : η ≠ ξ) (v : Block R f hf ξ) :
    blockProj R f hf hc η (blockInc R f hf hc ξ v) = 0 := by
  apply projection_inclusion_other R f.range hc _ _ _ _ _ v
  · rw [imageIrr_degree]
    exact η.realization.degree_eq_one_of_isMulCommutative
  · rw [imageIrr_degree]
    exact ξ.realization.degree_eq_one_of_isMulCommutative
  · exact fun h => hne (imageIrr_injective f hf h)

include hc

theorem block_rank (η : Irr H) :
    (Module.finrank ℂ (Block R f hf η) : ℤ) = coefficient (R.comp f) η :=
  rank_eq_coefficient R f hf hc η η.realization.degree_eq_one_of_isMulCommutative

theorem block_rank_sum :
    (∑ η : Irr H, Module.finrank ℂ (Block R f hf η)) = Module.finrank ℂ V := by
  have he : ((∑ η : Irr H, Module.finrank ℂ (Block R f hf η) : ℕ) : ℤ) =
      (Module.finrank ℂ V : ℤ) := by
    rw [Nat.cast_sum]
    simp_rw [block_rank R f hf hc]
    exact coefficient_sum (R.comp f)
  exact_mod_cast he

theorem block_scalar (z : H) (η : Irr H) (v : Block R f hf η) :
    R (f z) (blockInc R f hf hc η v) = blockInc R f hf hc η (η z • v) := by
  have hs := central_scalar R f.range hc (imageIrr f hf η)
    (by rw [imageIrr_degree]; exact η.realization.degree_eq_one_of_isMulCommutative)
    (MonoidHom.ofInjective hf z)
  have hv := congrArg (fun T : Module.End ℂ (Block R f hf η) => (T v).val) hs
  change R (f z) v.val = imageIrr f hf η (MonoidHom.ofInjective hf z) • v.val at hv
  rw [imageIrr_apply] at hv
  exact hv

theorem determinant_scalar (z : H) :
    LinearMap.det (R (f z)) = ∏ η : Irr H, (η z) ^ Module.finrank ℂ (Block R f hf η) :=
  det_of_component_scalars R (blockRep R f hf hc) (blockInc R f hf hc) (blockProj R f hf hc)
    (block_self R f hf hc) (block_orthogonal R f hf hc) (block_rank_sum R f hf hc)
    (R (f z)) (fun η => η z) (fun η v => block_scalar R f hf hc z η v)

def fillScalar (n z : H) (η : Irr H) : ℂ :=
  (1 / 2 : ℂ) * (1 - η n) * η z + 1 - (1 / 2 : ℂ) * (1 - η n)

theorem fill_block_scalar (n : H) (J : Module.End ℂ V) (hneg : R (f n) = -J)
    (z : H) (η : Irr H) (v : Block R f hf η) :
    plusFill J (R (f z)) (blockInc R f hf hc η v) =
      blockInc R f hf hc η (fillScalar n z η • v) := by
  have hj : J (blockInc R f hf hc η v) = -(η n) • blockInc R f hf hc η v := by
    have he := congrArg (fun T : Module.End ℂ V => T (blockInc R f hf hc η v)) hneg
    rw [block_scalar, map_smul] at he
    simpa only [LinearMap.neg_apply, neg_neg, neg_smul] using (congrArg Neg.neg he).symm
  simp only [plusFill, plusProjection, Module.End.mul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    block_scalar, map_smul, hj, map_add]
  unfold fillScalar
  module

theorem determinant_plusFill (n : H) (J : Module.End ℂ V) (hneg : R (f n) = -J) (z : H) :
    LinearMap.det (plusFill J (R (f z))) =
      ∏ η : Irr H, (fillScalar n z η) ^ Module.finrank ℂ (Block R f hf η) :=
  det_of_component_scalars R (blockRep R f hf hc) (blockInc R f hf hc) (blockProj R f hf hc)
    (block_self R f hf hc) (block_orthogonal R f hf hc) (block_rank_sum R f hf hc)
    (plusFill J (R (f z))) (fillScalar n z) (fun η v => fill_block_scalar R f hf hc n J hneg z η v)

end Feit.ConductorWidthUnitaryCBlocks

