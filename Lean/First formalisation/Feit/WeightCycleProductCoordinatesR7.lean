import Feit.WeightFiberCycleActionR6

/-! The complete equality-weight centralizer is a product over its actual
weight cycles. Every coordinate is read in the original matrix using e^i;
the return action is the genuine restriction of e^r. No Lang-surjectivity
or identity-holonomy premise is used. -/

noncomputable section
open scoped Classical
namespace Feit.WeightCycleProductCoordinatesR7
open Matrix WeightedZeroGradeBlocksR3 GeneralLinearWeightCentralizerR6
open WeightFiberPermutationR6 WeightFiberCycleR6 WeightFiberCycleActionR6
open WeightCentralizerFrobeniusPowerR6

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (e : Equiv.Perm I) (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)

abbrev Orbits := Quotient (Equiv.Perm.SameCycle.setoid (weightPermutation I w e he))

local instance orbitFintype : Fintype (Orbits I w e he) := Fintype.ofFinite _

def representative (o : Orbits I w e he) : Weight w := Quotient.out o

def length (o : Orbits I w e he) : ℕ := cycleLength I w e he (representative I w e he o)

theorem length_pos (o : Orbits I w e he) : 0<length I w e he o :=
  cycleLength_pos I w e he _

theorem representative_closed (o : Orbits I w e he) :
    ((weightPermutation I w e he)^(length I w e he o)) (representative I w e he o)=
      representative I w e he o := cycle_closed I w e he _

def cycleIndex (x : Σ o : Orbits I w e he, Fin (length I w e he o)) : Weight w :=
  (cycleEquiv I w e he (representative I w e he x.1) x.2).val

theorem cycleIndex_value (o : Orbits I w e he) (i : Fin (length I w e he o)) :
    cycleIndex I w e he ⟨o,i⟩=
      ((weightPermutation I w e he)^i.val) (representative I w e he o) := rfl

theorem cycleIndex_orbit (x : Σ o : Orbits I w e he, Fin (length I w e he o)) :
    (Quotient.mk _ (cycleIndex I w e he x) : Orbits I w e he)=x.1 := by
  exact (Quotient.sound (cycleEquiv I w e he (representative I w e he x.1) x.2).property).symm.trans
    (Quotient.out_eq x.1)

theorem cycleIndex_bijective : Function.Bijective (cycleIndex I w e he) := by
  constructor
  · rintro ⟨o,i⟩ ⟨p,j⟩ hij
    have hop : o=p := (cycleIndex_orbit I w e he ⟨o,i⟩).symm.trans
      ((congrArg (fun a => (Quotient.mk _ a : Orbits I w e he)) hij).trans
        (cycleIndex_orbit I w e he ⟨p,j⟩))
    subst p
    have hi : i=j := (cycleEquiv I w e he (representative I w e he o)).injective
      (Subtype.ext hij)
    subst j
    rfl
  · intro a
    let o : Orbits I w e he := Quotient.mk _ a
    have ha : (weightPermutation I w e he).SameCycle (representative I w e he o) a :=
      Quotient.exact (Quotient.out_eq o)
    obtain ⟨i,hi⟩ := (cycleEquiv I w e he (representative I w e he o)).surjective ⟨a,ha⟩
    exact ⟨⟨o,i⟩,congrArg Subtype.val hi⟩

def indexEquiv : (Σ o : Orbits I w e he, Fin (length I w e he o)) ≃ Weight w :=
  Equiv.ofBijective (cycleIndex I w e he) (cycleIndex_bijective I w e he)

theorem indexEquiv_value (o : Orbits I w e he) (i : Fin (length I w e he o)) :
    indexEquiv I w e he ⟨o,i⟩=
      ((weightPermutation I w e he)^i.val) (representative I w e he o) := rfl

variable (L : Type*) [Field L]

abbrev CycleFactors := ∀ o : Orbits I w e he,
  Fin (length I w e he o) → GeneralLinearGroup (Fiber w (representative I w e he o)) L

/-- Reindex the already proved full block product by the genuine cycle bijection. -/
def weightFactorsEquiv : GeneralLinearWeightBlocksR6.Factors I w L ≃*
    (∀ x : Σ o : Orbits I w e he, Fin (length I w e he o),
      GeneralLinearGroup (Fiber w (indexEquiv I w e he x)) L) where
  toEquiv := (Equiv.piCongrLeft
    (fun a : Weight w => GeneralLinearGroup (Fiber w a) L) (indexEquiv I w e he)).symm
  map_mul' _ _ := rfl

/-- Each cycle coordinate uses the literal power e^i, rather than a dimension choice. -/
def fiberFactorsEquiv :
    (∀ x : Σ o : Orbits I w e he, Fin (length I w e he o),
      GeneralLinearGroup (Fiber w (indexEquiv I w e he x)) L) ≃*
    (∀ x : Σ o : Orbits I w e he, Fin (length I w e he o),
      GeneralLinearGroup (Fiber w (representative I w e he x.1)) L) :=
  MulEquiv.piCongrRight (fun x =>
    (powerBlockEquiv I w L e he (representative I w e he x.1) x.2.val).symm)

def curryFactorsEquiv :
    (∀ x : Σ o : Orbits I w e he, Fin (length I w e he o),
      GeneralLinearGroup (Fiber w (representative I w e he x.1)) L) ≃*
    CycleFactors I w e he L where
  toEquiv := Equiv.piCurry (fun o (_ : Fin (length I w e he o)) =>
    GeneralLinearGroup (Fiber w (representative I w e he o)) L)
  map_mul' _ _ := rfl

/-- The SAME original centralizer, with all original matrix blocks accounted for. -/
def centralizerEquiv : centralizer I w L ≃* CycleFactors I w e he L :=
  (GeneralLinearWeightBlocksR6.centralizerEquiv I w L).trans
    ((weightFactorsEquiv I w e he L).trans
      ((fiberFactorsEquiv I w e he L).trans (curryFactorsEquiv I w e he L)))

theorem centralizerEquiv_apply (g : centralizer I w L) (o : Orbits I w e he) :
    centralizerEquiv I w e he L g o=
      coordinates I w L e he (representative I w e he o) (length I w e he o) g := rfl

theorem centralizerEquiv_entry (g : centralizer I w L) (o : Orbits I w e he)
    (i : Fin (length I w e he o)) (x y : Fiber w (representative I w e he o)) :
    (centralizerEquiv I w e he L g o i).val x y=
      g.val.val ((e^i.val) x.val) ((e^i.val) y.val) := rfl

theorem centralizerEquiv_inverse_entry (g : centralizer I w L) (o : Orbits I w e he)
    (i : Fin (length I w e he o)) (x y : Fiber w (representative I w e he o)) :
    (centralizerEquiv I w e he L g o i).inv x y=
      g.val.inv ((e^i.val) x.val) ((e^i.val) y.val) := rfl

theorem assemble_entry (B : CycleFactors I w e he L) (o : Orbits I w e he)
    (i : Fin (length I w e he o)) (x y : Fiber w (representative I w e he o)) :
    ((centralizerEquiv I w e he L).symm B).val.val
      ((e^i.val) x.val) ((e^i.val) y.val)=(B o i).val x y := by
  have h := centralizerEquiv_entry I w e he L ((centralizerEquiv I w e he L).symm B) o i x y
  rw [MulEquiv.apply_symm_apply] at h
  exact h.symm

theorem coordinates_skewCyclicAction (a : Weight w) (r : ℕ) (hr : 0<r)
    (hclose : ((weightPermutation I w e he)^r) a=a)
    (graph : Bool) (f : L ≃+* L) (g : centralizer I w L) :
    coordinates I w L e he a r (action I L w e he graph f g)=
      SkewCyclicProductLangR6.skewCyclicAction (localAction I w L a graph f)
        (returnAction I w L e he a r hclose) r (coordinates I w L e he a r g) := by
  cases r with
  | zero => exact (Nat.not_lt_zero _ hr).elim
  | succ r => exact coordinates_action I w L e he a r hclose graph f g

def productAction (graph : Bool) (f : L ≃+* L) : MulAut (CycleFactors I w e he L) :=
  MulEquiv.piCongrRight (fun o =>
    SkewCyclicProductLangR6.skewCyclicAction
      (localAction I w L (representative I w e he o) graph f)
      (returnAction I w L e he (representative I w e he o) (length I w e he o)
        (representative_closed I w e he o)) (length I w e he o))

theorem productAction_at (graph : Bool) (f : L ≃+* L)
    (B : CycleFactors I w e he L) (o : Orbits I w e he) :
    productAction I w e he L graph f B o=
      SkewCyclicProductLangR6.skewCyclicAction
        (localAction I w L (representative I w e he o) graph f)
        (returnAction I w L e he (representative I w e he o) (length I w e he o)
          (representative_closed I w e he o)) (length I w e he o) (B o) := rfl

theorem centralizerEquiv_action (graph : Bool) (f : L ≃+* L) (g : centralizer I w L) :
    centralizerEquiv I w e he L (action I L w e he graph f g)=
      productAction I w e he L graph f (centralizerEquiv I w e he L g) := by
  funext o
  exact coordinates_skewCyclicAction I w e he L (representative I w e he o)
    (length I w e he o) (length_pos I w e he o) (representative_closed I w e he o) graph f g

theorem assemble_action (graph : Bool) (f : L ≃+* L) (B : CycleFactors I w e he L) :
    (centralizerEquiv I w e he L).symm (productAction I w e he L graph f B)=
      action I L w e he graph f ((centralizerEquiv I w e he L).symm B) := by
  apply (centralizerEquiv I w e he L).injective
  rw [MulEquiv.apply_symm_apply,centralizerEquiv_action,MulEquiv.apply_symm_apply]

theorem inclusion_action (graph : Bool) (f : L ≃+* L) (B : CycleFactors I w e he L) :
    ((centralizerEquiv I w e he L).symm (productAction I w e he L graph f B)).val=
      ambient I L e graph f (((centralizerEquiv I w e he L).symm B).val) := by
  rw [assemble_action]
  rfl

end Feit.WeightCycleProductCoordinatesR7
