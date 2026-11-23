import Feit.B3LinearOriginalBlockSelectionR49
import Feit.B3LinearOriginalProjectorR46

/-! Restrict the original HL relations and six-word formulas to the SAME
central shape range. The selected braid/cross/square and matrix-word laws
are consequences of the whole operators and their literal restrictions. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.B3LinearOriginalBlockRelationsR49
open Representation B3LinearOriginalBlockSelectionR49 B3LinearOriginalProjectorR46
open StandardMatrixProductCornerR2
variable {K G V I : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Fintype I] [DecidableEq I]
  (n : I → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (rho : Representation K G V)
  (eta : MatrixProduct (K:=K) n →ₐ[K] IntertwiningMap rho rho) (i : I)
local instance endRing : Ring (IntertwiningMap rho rho) := fast_instance%
  { (inferInstance : Semiring (IntertwiningMap rho rho)),
    (inferInstance : AddCommGroup (IntertwiningMap rho rho)) with
    intCast := fun z => z • (1 : IntertwiningMap rho rho)
    intCast_ofNat := natCast_zsmul _
    intCast_negSucc := negSucc_zsmul _ }
local notation "p" => shapeProjector n rho eta i
local notation "Rp" => Subrepresentation.toRepresentation
  (IntertwiningMap.range rho rho (shapeProjector n rho eta i))
local instance selectedAdd : AddCommGroup ↥(p).range.toSubmodule :=
  Submodule.addCommGroup (p).range.toSubmodule
local instance selectedModule : Module K ↥(p).range.toSubmodule :=
  Submodule.module (p).range.toSubmodule
local instance selectedRing : Ring (IntertwiningMap Rp Rp) := fast_instance%
  { (inferInstance : Semiring (IntertwiningMap Rp Rp)),
    (inferInstance : AddCommGroup (IntertwiningMap Rp Rp)) with
    intCast := fun z => z • (1 : IntertwiningMap Rp Rp)
    intCast_ofNat := natCast_zsmul _
    intCast_negSucc := negSucc_zsmul _ }
variable (a b j : (IntertwiningMap rho rho)ˣ)
  (ha : Commute (shapeProjector n rho eta i) (a : IntertwiningMap rho rho))
  (hb : Commute (shapeProjector n rho eta i) (b : IntertwiningMap rho rho))
  (hj : Commute (shapeProjector n rho eta i) (j : IntertwiningMap rho rho))
local notation "sa" => selectedJ n rho eta i a ha
local notation "sb" => selectedJ n rho eta i b hb
local notation "sj" => selectedJ n rho eta i j hj

include ha hb in
theorem selected_braid (h : a*b*a=b*a*b) : sa*sb*sa=sb*sa*sb := by
  apply Units.ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (((sa).val * (sb).val * (sa).val) x : V)=(((sb).val * (sa).val * (sb).val) x : V)
  have hv := congrArg (fun u : (IntertwiningMap rho rho)ˣ => u.val (x : V)) h
  simpa only [Units.val_mul,IntertwiningMap.mul_apply,selectedJ_apply] using hv

include ha hb hj in
theorem selected_cross_left (h : j*a=b*j) : sj*sa=sb*sj := by
  apply Units.ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (((sj).val * (sa).val) x : V)=(((sb).val * (sj).val) x : V)
  have hv := congrArg (fun u : (IntertwiningMap rho rho)ˣ => u.val (x : V)) h
  simpa only [Units.val_mul,IntertwiningMap.mul_apply,selectedJ_apply] using hv

include ha hb hj in
theorem selected_cross_right (h : j*b=a*j) : sj*sb=sa*sj := by
  apply Units.ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (((sj).val * (sb).val) x : V)=(((sa).val * (sj).val) x : V)
  have hv := congrArg (fun u : (IntertwiningMap rho rho)ˣ => u.val (x : V)) h
  simpa only [Units.val_mul,IntertwiningMap.mul_apply,selectedJ_apply] using hv

include hj in
theorem selected_square (c : K) (h : (j : IntertwiningMap rho rho)^2=c • 1) :
    (sj : IntertwiningMap Rp Rp)^2=c • 1 := by
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (((sj).val ^ 2) x : V)=((c • (1 : IntertwiningMap Rp Rp)) x : V)
  have hv := congrArg (fun u : IntertwiningMap rho rho => u (x : V)) h
  simpa only [pow_two,IntertwiningMap.mul_apply,selectedJ_apply,
    IntertwiningMap.smul_apply,IntertwiningMap.coe_one,id_eq,Submodule.coe_smul] using hv

include ha hb in
theorem selected_word_apply (k : Fin 6) (x : ↥(p).range.toSubmodule) :
    (word (sa : IntertwiningMap Rp Rp) (sb : IntertwiningMap Rp Rp) k x : V)=
      word (a : IntertwiningMap rho rho) (b : IntertwiningMap rho rho) k (x : V) := by
  fin_cases k <;> simp [word,IntertwiningMap.mul_apply,selectedJ_apply]

include ha hb in
theorem selected_matrix_words (M : Matrix (n i) (n i) K) (coeff : Fin 6 → K)
    (h : eta (Pi.single i M) = ∑ k, coeff k •
      word (a : IntertwiningMap rho rho) (b : IntertwiningMap rho rho) k) :
    selectedEta n rho eta i M=∑ k, coeff k •
      word (sa : IntertwiningMap Rp Rp) (sb : IntertwiningMap Rp Rp) k := by
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (selectedEta n rho eta i M x : V)=
    ((∑ k, coeff k • word (sa : IntertwiningMap Rp Rp) (sb : IntertwiningMap Rp Rp) k) x : V)
  rw [selectedEta_apply]
  have hv := congrArg (fun u : IntertwiningMap rho rho => u (x : V)) h
  simpa only [IntertwiningMap.sum_apply,IntertwiningMap.smul_apply,
    Submodule.coe_sum,Submodule.coe_smul,selected_word_apply] using hv

set_option pp.maxSteps 20000 in
#check selected_braid
set_option pp.maxSteps 20000 in
#check selected_cross_left
set_option pp.maxSteps 20000 in
#check selected_square
set_option pp.maxSteps 20000 in
#check selected_matrix_words
end Feit.B3LinearOriginalBlockRelationsR49
