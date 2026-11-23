import Feit.WeightFiberReturnReversalR7
import Feit.WeightCommutingLiftGroupR7
import Feit.WeightCycleIndexCoordinatesR7
import Feit.WeightBlockReversalR7

/-! Lift a block reflection through the original multiplicity indices using
actual commuting index lifts and the actual return permutations. The result
reverses e and induces precisely the prescribed block reflection. It is not
asserted to be involutive. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.WeightBlockReflectionLiftR7
open WeightedZeroGradeBlocksR3 (Weight Fiber)
open WeightFiberPermutationR6 WeightFiberCycleR6 WeightCycleProductCoordinatesR7
open WeightCycleIndexCoordinatesR7 WeightCommutingLiftGroupR7
open WeightFiberReturnReversalR7 WeightBlockReversalR7
variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (e : Equiv.Perm I) (he : ∀i j,w (e i)=w (e j) ↔ w i=w j)
local notation "E" => weightPermutation I w e he
variable (R : Equiv.Perm (Weight w)) (hR : ∀a,R (weightPermutation I w e he a)=(weightPermutation I w e he).symm (R a))
  (hlift : ∀a,∃u : indexGroup I w e,projection I w e u a=R a)

include hR in
theorem reflection_power (a : Weight w) (m : ℕ) :
    R ((E^m) a)=(E^m).symm (R a) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    calc
      R ((E^(m+1)) a)=R (E ((E^m) a)) := by rw [pow_succ',Equiv.Perm.mul_apply]
      _=(E).symm ((E^m).symm (R a)) := by rw [hR,ih]
      _=(E^(m+1)).symm (R a) := by
        apply (E^(m+1)).injective
        rw [Equiv.apply_symm_apply,pow_succ,Equiv.Perm.mul_apply,
          Equiv.apply_symm_apply,Equiv.apply_symm_apply]

include hR in
theorem reflected_closed (o : Orbits I w e he) :
    (E^(length I w e he o)) (R (representative I w e he o))=R (representative I w e he o) := by
  have h := reflection_power I w e he R hR (representative I w e he o) (length I w e he o)
  rw [representative_closed] at h
  exact (congrArg (E^(length I w e he o)) h).trans (Equiv.apply_symm_apply _ _)

def chosenLift (o : Orbits I w e he) : indexGroup I w e :=
  Classical.choose (hlift (representative I w e he o))

theorem chosenLift_value (o : Orbits I w e he) :
    projection I w e (chosenLift I w e he R hlift o) (representative I w e he o)=
      R (representative I w e he o) := Classical.choose_spec (hlift _)

def baseAnti (o : Orbits I w e he) : Fiber w (representative I w e he o) ≃
    Fiber w (R (representative I w e he o)) :=
  antiReturnEquiv I w e (chosenLift I w e he R hlift o).val he
    (chosenLift I w e he R hlift o).property.1 _ _ (chosenLift_value I w e he R hlift o)
    (length I w e he o) (representative_closed I w e he o)

include hR in
theorem baseAnti_return (o : Orbits I w e he) (x : Fiber w (representative I w e he o)) :
    (baseAnti I w e he R hlift o
      (returnPermutation I w e he _ (length I w e he o) (representative_closed I w e he o) x)).val=
    (e^(length I w e he o)).symm (baseAnti I w e he R hlift o x).val :=
  antiReturnEquiv_value_step I w e (chosenLift I w e he R hlift o).val he
    (chosenLift I w e he R hlift o).property.1 (chosenLift I w e he R hlift o).property.2
    _ _ (chosenLift_value I w e he R hlift o) _ (representative_closed I w e he o)
    (reflected_closed I w e he R hR o) x

def reverseData (x : Coordinates I w e he) : I :=
  (e^x.2.1.val).symm (baseAnti I w e he R hlift x.1 x.2.2).val

include hR in
theorem reverseData_weight (x : Coordinates I w e he) :
    weightPoint I w (reverseData I w e he R hlift x)=R (cycleIndex I w e he ⟨x.1,x.2.1⟩) := by
  have h := weightPoint_zpow I w e he (baseAnti I w e he R hlift x.1 x.2.2).val (-(x.2.1.val:ℤ))
  have hp : weightPoint I w (baseAnti I w e he R hlift x.1 x.2.2).val=
      R (representative I w e he x.1) := Subtype.ext (baseAnti I w e he R hlift x.1 x.2.2).property
  simp only [zpow_neg,zpow_natCast,Equiv.Perm.inv_def] at h
  exact (h.trans (congrArg (E^x.2.1.val).symm hp)).trans
    (reflection_power I w e he R hR _ x.2.1.val).symm

include hR in
theorem reverseData_injective : Function.Injective (reverseData I w e he R hlift) := by
  rintro ⟨o,i,x⟩ ⟨p,j,y⟩ h
  have hw : cycleIndex I w e he ⟨o,i⟩=cycleIndex I w e he ⟨p,j⟩ := by
    apply R.injective
    exact (reverseData_weight I w e he R hR hlift ⟨o,i,x⟩).symm.trans
      ((congrArg (weightPoint I w) h).trans (reverseData_weight I w e he R hR hlift ⟨p,j,y⟩))
  have hi := (cycleIndex_bijective I w e he).injective hw
  have hop : o=p := congrArg Sigma.fst hi
  subst p
  have hij : i=j := Sigma.mk.inj_iff.mp hi |>.2 |> eq_of_heq
  subst j
  have hxy : x=y := (baseAnti I w e he R hlift o).injective
    (Subtype.ext ((e^i.val).symm.injective h))
  subst y
  rfl

def liftFun (x : I) : I := reverseData I w e he R hlift ((coordinateEquiv I w e he).symm x)

include hR in
theorem liftFun_injective : Function.Injective (liftFun I w e he R hlift) :=
  (reverseData_injective I w e he R hR hlift).comp (coordinateEquiv I w e he).symm.injective

def lift : Equiv.Perm I := Equiv.ofBijective (liftFun I w e he R hlift)
  ⟨liftFun_injective I w e he R hR hlift,
    Finite.surjective_of_injective (liftFun_injective I w e he R hR hlift)⟩

theorem lift_value (o : Orbits I w e he) (i : Fin (length I w e he o))
    (x : Fiber w (representative I w e he o)) :
    lift I w e he R hR hlift (coordinateEquiv I w e he ⟨o,i,x⟩)=
      (e^i.val).symm (baseAnti I w e he R hlift o x).val := by
  change reverseData I w e he R hlift
    ((coordinateEquiv I w e he).symm (coordinateEquiv I w e he ⟨o,i,x⟩))=_
  rw [Equiv.symm_apply_apply]
  rfl

theorem lift_weight (x : I) :
    weightPoint I w (lift I w e he R hR hlift x)=R (weightPoint I w x) := by
  obtain ⟨⟨o,i,y⟩,rfl⟩ := (coordinateEquiv I w e he).surjective x
  have hw : weightPoint I w (coordinateEquiv I w e he ⟨o,i,y⟩)=cycleIndex I w e he ⟨o,i⟩ :=
    Subtype.ext (assemble_weight I w e he ⟨o,i,y⟩)
  rw [hw,lift_value]
  exact reverseData_weight I w e he R hR hlift ⟨o,i,y⟩

private theorem inverse_power_step (m : ℕ) (x : I) :
    (e^(m+1)).symm x=e.symm ((e^m).symm x) := by
  apply (e^(m+1)).injective
  rw [Equiv.apply_symm_apply,pow_succ,Equiv.Perm.mul_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem lift_step (x : I) :
    lift I w e he R hR hlift (e x)=e.symm (lift I w e he R hR hlift x) := by
  obtain ⟨⟨o,i,y⟩,rfl⟩ := (coordinateEquiv I w e he).surjective x
  by_cases hi : i.val+1<length I w e he o
  · rw [step_interior I w e he o i y hi,lift_value,lift_value]
    exact inverse_power_step I e i.val _
  · have hi' : i.val+1=length I w e he o := by omega
    rw [step_last I w e he o i y hi',lift_value,lift_value]
    change (baseAnti I w e he R hlift o
      (returnPermutation I w e he _ _ (representative_closed I w e he o) y)).val=_
    rw [baseAnti_return I w e he R hR hlift o y]
    exact (congrArg (fun m => (e^m).symm (baseAnti I w e he R hlift o y).val) hi'.symm).trans
      (inverse_power_step I e i.val _)

theorem lift_conjugates :
    lift I w e he R hR hlift * e * (lift I w e he R hR hlift)⁻¹=e⁻¹ := by
  apply Equiv.ext
  intro x
  change lift I w e he R hR hlift (e ((lift I w e he R hR hlift).symm x))=e.symm x
  rw [lift_step,Equiv.apply_symm_apply]

theorem lift_fibers (i j : I) :
    w (lift I w e he R hR hlift i)=w (lift I w e he R hR hlift j) ↔ w i=w j := by
  constructor
  · intro h
    have heq := (lift_weight I w e he R hR hlift i).symm.trans
      ((Subtype.ext h).trans (lift_weight I w e he R hR hlift j))
    exact congrArg Subtype.val (R.injective heq)
  · intro h
    exact congrArg Subtype.val ((lift_weight I w e he R hR hlift i).trans
      ((congrArg R (Subtype.ext h)).trans (lift_weight I w e he R hR hlift j).symm))

end Feit.WeightBlockReflectionLiftR7
