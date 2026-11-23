import Feit.WeightedAffineCommutatorR7
import Feit.ScalarLabelAffineOrbitActionR6
import Feit.WeightFiberPermutationR6
import Feit.MatrixPrimeFrobeniusR6

/-! Actual multiplicity-preserving scalar corrections commute on the full
H-orbit quotient and on the original all-pair weight blocks whenever their
literal scalar automorphisms commute. This does not assert commutation of
index permutations or a simultaneous reversal lift. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelCommutingBlockActionsR7
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelGraphOrbitQuotientR6 ScalarLabelAllGraphWeightsR6
open ScalarLabelAffineOrbitActionR6 WeightFiberPermutationR6
open WeightedZeroGradeBlocksR3 (Weight Fiber)

section Generic
variable (I : Type*) (w : I → ℤ) (u v : Equiv.Perm I)
  (hu : ∀i j,w (u i)=w (u j) ↔w i=w j)
  (hv : ∀i j,w (v i)=w (v j) ↔w i=w j)

theorem weightPermutation_commute (h : ∀i,w (u (v i))=w (v (u i))) :
    Commute (weightPermutation I w u hu) (weightPermutation I w v hv) := by
  apply Equiv.ext
  intro a
  apply Subtype.ext
  let i : Fiber w a := ⟨Classical.choose a.property,Classical.choose_spec a.property⟩
  calc
    _=w (u (v i.val)) := weightPermutation_value I w u hu _ (fiberEquiv I w v hv a _ rfl i)
    _=w (v (u i.val)) := h i.val
    _=_ := (weightPermutation_value I w v hv _ (fiberEquiv I w u hu a _ rfl i)).symm
end Generic

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n)
  (sigma tau : MulAut Lˣ) (c b : Lˣ)
  (hc : ∀x,weight L phi d n lam (c*sigma x)=weight L phi d n lam x)
  (hb : ∀x,weight L phi d n lam (b*tau x)=weight L phi d n lam x)

local instance orbitFintype : Fintype (Orbit L phi d n lam) := Fintype.ofFinite _

include hc hb in
theorem orbit_commute (hcomm : Commute sigma tau) :
    Commute (orbitAction L phi d n lam sigma c hc) (orbitAction L phi d n lam tau b hb) := by
  apply Equiv.ext
  intro x
  induction x using Quotient.inductionOn with
  | h i =>
    change orbitAction L phi d n lam sigma c hc
      (orbitAction L phi d n lam tau b hb (orbitClass L phi d n lam i))=
      orbitAction L phi d n lam tau b hb
        (orbitAction L phi d n lam sigma c hc (orbitClass L phi d n lam i))
    rw [orbitAction_class,orbitAction_class,orbitAction_class,orbitAction_class]
    apply (orbitClass_eq_iff L phi d n lam _ _).mpr
    simp only [indexAction_eigenvalue]
    exact WeightedAffineCommutatorR7.composition_rel (weight L phi d n lam) sigma tau c b hc hb hcomm _

variable (z : Lˣ)
  (hgraph : ∀x,weight L phi d n lam (z*x⁻¹)=weight L phi d n lam x)
local notation "W" => sourceWeights L phi d n lam z hgraph
local notation "S" => Index L phi d n lam

include hc hb in
theorem source_weight_comp (hcomm : Commute sigma tau) (i : S) :
    W (indexAction L phi d n lam sigma c hc (indexAction L phi d n lam tau b hb i))=
      W (indexAction L phi d n lam tau b hb (indexAction L phi d n lam sigma c hc i)) := by
  have ho := congrArg (fun a : Equiv.Perm (Orbit L phi d n lam) => a (orbitClass L phi d n lam i))
    (orbit_commute L phi d n lam sigma tau c b hc hb hcomm).eq
  change orbitAction L phi d n lam sigma c hc
    (orbitAction L phi d n lam tau b hb (orbitClass L phi d n lam i))=
    orbitAction L phi d n lam tau b hb
      (orbitAction L phi d n lam sigma c hc (orbitClass L phi d n lam i)) at ho
  rw [orbitAction_class,orbitAction_class,orbitAction_class,orbitAction_class] at ho
  exact congrArg (FiniteInvolutionSeparatingWeightsR6.weights (Orbit L phi d n lam)
    (ScalarLabelGraphOrbitQuotientR6.graph L phi d n lam z hgraph)) ho

theorem source_blocks_commute (hcomm : Commute sigma tau) :
    Commute
      (weightPermutation S W (indexAction L phi d n lam sigma c hc)
        (weight_fibers L phi d n lam sigma c hc z hgraph))
      (weightPermutation S W (indexAction L phi d n lam tau b hb)
        (weight_fibers L phi d n lam tau b hb z hgraph)) :=
  weightPermutation_commute S W _ _ _ _ (source_weight_comp L phi d n lam sigma tau c b hc hb z hgraph hcomm)

omit phi d n lam sigma tau c b hc hb z hgraph [Finite (fixedTorus phi d)] in
theorem inverse_commute (sigma : MulAut Lˣ) : Commute (MulEquiv.inv Lˣ) sigma := by
  apply MulEquiv.ext
  intro x
  exact (map_inv sigma x).symm

omit phi d n lam sigma tau c b hc hb z hgraph [Finite (fixedTorus phi d)] in
theorem prime_powers_commute [IsAlgClosed L] (p : ℕ) [Fact p.Prime] [CharP L p] (a b : ℕ) :
    Commute (Units.mapEquiv (iterateFrobeniusEquiv L p a).toMulEquiv)
      (Units.mapEquiv (iterateFrobeniusEquiv L p b).toMulEquiv) := by
  apply MulEquiv.ext
  intro x
  apply Units.ext
  change ((x:L)^(p^b))^(p^a)=((x:L)^(p^a))^(p^b)
  rw [←pow_mul,←pow_mul,Nat.mul_comm (p^b) (p^a)]

end Feit.ScalarLabelCommutingBlockActionsR7
