import Feit.WeightCycleProductCoordinatesR7

/-! Actual multiplicity indices, rather than block matrices, in weight-cycle
coordinates. The original e^i is retained on every fibre; the last step is
the genuine e^r return permutation. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.WeightCycleIndexCoordinatesR7
open WeightedZeroGradeBlocksR3 (Weight Fiber)
open WeightFiberPermutationR6 WeightFiberCycleR6 WeightCycleProductCoordinatesR7
variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (e : Equiv.Perm I) (he : ∀i j,w (e i)=w (e j) ↔ w i=w j)

abbrev Coordinates := Σo : Orbits I w e he,
  Fin (length I w e he o) × Fiber w (representative I w e he o)

def assemble (x : Coordinates I w e he) : I := (e^x.2.1.val) x.2.2.val

theorem assemble_weight (x : Coordinates I w e he) :
    w (assemble I w e he x)=(cycleIndex I w e he ⟨x.1,x.2.1⟩).val :=
  (power_weight_value I w e he _ x.2.2 x.2.1.val).symm

theorem assemble_bijective : Function.Bijective (assemble I w e he) := by
  constructor
  · rintro ⟨o,i,x⟩ ⟨p,j,y⟩ h
    have hw : cycleIndex I w e he ⟨o,i⟩=cycleIndex I w e he ⟨p,j⟩ := by
      apply Subtype.ext
      exact (assemble_weight I w e he ⟨o,i,x⟩).symm.trans
        ((congrArg w h).trans (assemble_weight I w e he ⟨p,j,y⟩))
    have hi := (cycleIndex_bijective I w e he).injective hw
    have hop : o=p := congrArg Sigma.fst hi
    subst p
    have hij : i=j := Sigma.mk.inj_iff.mp hi |>.2 |> eq_of_heq
    subst j
    have hxy : x=y := Subtype.ext ((e^i.val).injective h)
    subst y
    rfl
  · intro x
    let a : Weight w := ⟨w x,⟨x,rfl⟩⟩
    obtain ⟨⟨o,i⟩,hi⟩ := (cycleIndex_bijective I w e he).surjective a
    let y : Fiber w (cycleIndex I w e he ⟨o,i⟩) := ⟨x,congrArg Subtype.val hi.symm⟩
    let z := (powerFiberEquiv I w e he (representative I w e he o) i.val).symm y
    refine ⟨⟨o,i,z⟩,?_⟩
    exact congrArg Subtype.val ((powerFiberEquiv I w e he (representative I w e he o) i.val).apply_symm_apply y)

def coordinateEquiv : Coordinates I w e he ≃ I :=
  Equiv.ofBijective (assemble I w e he) (assemble_bijective I w e he)

theorem coordinateEquiv_value (o : Orbits I w e he) (i : Fin (length I w e he o))
    (x : Fiber w (representative I w e he o)) :
    coordinateEquiv I w e he ⟨o,i,x⟩=(e^i.val) x.val := rfl

theorem step_interior (o : Orbits I w e he) (i : Fin (length I w e he o))
    (x : Fiber w (representative I w e he o)) (hi : i.val+1<length I w e he o) :
    e (coordinateEquiv I w e he ⟨o,i,x⟩)=coordinateEquiv I w e he ⟨o,⟨i.val+1,hi⟩,x⟩ := by
  change e ((e^i.val) x.val)=(e^(i.val+1)) x.val
  rw [pow_succ']
  rfl

theorem step_last (o : Orbits I w e he) (i : Fin (length I w e he o))
    (x : Fiber w (representative I w e he o)) (hi : i.val+1=length I w e he o) :
    e (coordinateEquiv I w e he ⟨o,i,x⟩)=coordinateEquiv I w e he
      ⟨o,⟨0,length_pos I w e he o⟩,
        returnPermutation I w e he (representative I w e he o) (length I w e he o)
          (representative_closed I w e he o) x⟩ := by
  change e ((e^i.val) x.val)=(e^(length I w e he o)) x.val
  calc
    e ((e^i.val) x.val)=(e^(i.val+1)) x.val := by rw [pow_succ']; rfl
    _=(e^(length I w e he o)) x.val := congrArg (fun m : ℕ => (e^m) x.val) hi

end Feit.WeightCycleIndexCoordinatesR7
