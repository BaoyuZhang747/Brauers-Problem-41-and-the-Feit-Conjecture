import Feit.PairedWeightGraphCocharacterR6

/-! Integer weights for every two-cycle of an actual finite involution.
The chosen enumeration only selects signs and distinct magnitudes. The weight
fibres are intrinsic: every moved point is a singleton and all fixed points
form the zero fibre. Consequently every permutation commuting with the
involution preserves the block equivalence relation. This is finite arithmetic
for typea_proper_levi.tex 63--71, not a rational Levi identification. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteInvolutionSeparatingWeightsR6

variable (Y : Type*) [Fintype Y] [DecidableEq Y]

def rank (y : Y) : ℕ := (Fintype.equivFin Y y).val

omit [DecidableEq Y] in
theorem rank_injective : Function.Injective (rank Y) := by
  intro y z h
  apply (Fintype.equivFin Y).injective
  exact Fin.ext h

def weights (pi : Equiv.Perm Y) (y : Y) : ℤ :=
  if rank Y y < rank Y (pi y) then (rank Y y : ℤ)+1
  else if rank Y (pi y) < rank Y y then -((rank Y (pi y) : ℤ)+1)
  else 0

theorem weights_reverse (pi : Equiv.Perm Y) (hpi : Function.Involutive pi) (y : Y) :
    weights Y pi (pi y) = -weights Y pi y := by
  have hyy : pi (pi y)=y := hpi y
  simp only [weights,hyy]
  split_ifs <;> omega

theorem weights_zero_iff (pi : Equiv.Perm Y) (y : Y) :
    weights Y pi y=0 ↔ pi y=y := by
  constructor
  · intro h
    apply rank_injective Y
    simp only [weights] at h
    split_ifs at h <;> omega
  · intro h
    simp only [weights,h,lt_self_iff_false,if_false]

theorem weights_eq_iff (pi : Equiv.Perm Y) (y z : Y) :
    weights Y pi y=weights Y pi z ↔
      y=z ∨ (pi y=y ∧ pi z=z) := by
  constructor
  · intro h
    simp only [weights] at h
    split_ifs at h <;> first
    | (left; apply rank_injective Y; omega)
    | (left; apply pi.injective; apply rank_injective Y; omega)
    | (right; constructor <;> apply rank_injective Y <;> omega)
  · rintro (rfl | ⟨hy,hz⟩)
    · rfl
    · rw [(weights_zero_iff Y pi y).mpr hy,(weights_zero_iff Y pi z).mpr hz]

theorem fibers_commuting (pi tau : Equiv.Perm Y) (hcomm : Function.Commute pi tau)
    (y z : Y) :
    weights Y pi (tau y)=weights Y pi (tau z) ↔
      weights Y pi y=weights Y pi z := by
  have hy : pi (tau y)=tau y ↔ pi y=y := by
    rw [hcomm y]
    exact tau.injective.eq_iff
  have hz : pi (tau z)=tau z ↔ pi z=z := by
    rw [hcomm z]
    exact tau.injective.eq_iff
  rw [weights_eq_iff,weights_eq_iff,hy,hz,tau.injective.eq_iff]

theorem weighted_sum (pi : Equiv.Perm Y) (hpi : Function.Involutive pi)
    (d : Y → ℤ) (hd : ∀ y,d (pi y)=d y) :
    ∑ y,weights Y pi y*d y=0 := by
  apply GeneralLinearCorrectedGraphR6.weights_sum Y (fun y => weights Y pi y*d y) pi
  intro y
  rw [weights_reverse Y pi hpi,hd,neg_mul]

theorem exists_positive (pi : Equiv.Perm Y) (hpi : Function.Involutive pi)
    (hmoved : ∃ y,pi y≠y) : ∃ y,0<weights Y pi y := by
  obtain ⟨y,hy⟩ := hmoved
  have hn : weights Y pi y≠0 := mt (weights_zero_iff Y pi y).mp hy
  by_cases hp : 0<weights Y pi y
  · exact ⟨y,hp⟩
  · refine ⟨pi y,?_⟩
    rw [weights_reverse Y pi hpi]
    omega

end Feit.FiniteInvolutionSeparatingWeightsR6
