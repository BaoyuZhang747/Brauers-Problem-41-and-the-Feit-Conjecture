import Feit.IrrGaloisActions

/-! The SAME unipotent-character transport between the two real-odd forms.
The common group is the actual product of the paired factor fixed groups.
Its maps into C+ and C- need not be surjective on finite points. The raw
input is the two unipotent pullback bijections and their literal values;
no transport or equivariance of a transport is supplied. In the original
application these come from central isogeny and the factor-cycle graph.
Field/normalizer reindexing must use that SAME graph, with opposition and
inner adjustments justified on the actual unipotent characters. No section
of the component quotient or finite centralizer product is asserted. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8RealOddOriginalUnipotentTransportR50

variable (Cplus Cminus B : Type*) [Group Cplus] [Group Cminus] [Group B]

structure Source where
  plus : Set (Irr Cplus)
  minus : Set (Irr Cminus)
  common : Set (Irr B)
  piPlus : B →* Cplus
  piMinus : B →* Cminus
  ePlus : plus ≃ common
  eMinus : minus ≃ common
  plus_value : ∀ (u : plus) (x : B), (ePlus u).val x = u.val (piPlus x)
  minus_value : ∀ (u : minus) (x : B), (eMinus u).val x = u.val (piMinus x)

variable {Cplus Cminus B}
variable (D : Source Cplus Cminus B)

def sameLabel : D.plus ≃ D.minus := D.ePlus.trans D.eMinus.symm

theorem sameLabel_trace (u : D.plus) (x : B) :
    (sameLabel D u).val (D.piMinus x) = u.val (D.piPlus x) := by
  calc
    _ = (D.eMinus (sameLabel D u)).val x := (D.minus_value _ x).symm
    _ = (D.ePlus u).val x := by
      rw [sameLabel, Equiv.trans_apply, Equiv.apply_symm_apply]
    _ = _ := D.plus_value u x

private theorem minus_ext (u v : D.minus)
    (h : ∀ x : B, u.val (D.piMinus x) = v.val (D.piMinus x)) : u = v := by
  apply D.eMinus.injective
  apply Subtype.ext
  apply Irr.ext
  intro x
  rw [D.minus_value, D.minus_value]
  exact h x

/-- Pointwise coefficient action commutes with the newly constructed T.
The two maps are the actual coefficient actions on the two unipotent sets. -/
theorem original_coefficient_equivariant
    (sigma : ℂ → ℂ) (aPlus : D.plus → D.plus) (aMinus : D.minus → D.minus)
    (hPlus : ∀ u x, (aPlus u).val x = sigma (u.val x))
    (hMinus : ∀ u x, (aMinus u).val x = sigma (u.val x))
    (u : D.plus) : sameLabel D (aPlus u) = aMinus (sameLabel D u) := by
  apply minus_ext D
  intro x
  rw [sameLabel_trace, hPlus, hMinus, sameLabel_trace]

/-- A common factor reindexing transports the two actual domain actions.
In particular no action on the common labels or T-equivariance is assumed. -/
theorem original_reindex_equivariant
    (reindex : B → B) (aPlus : D.plus → D.plus) (aMinus : D.minus → D.minus)
    (hPlus : ∀ u x, (aPlus u).val (D.piPlus x) = u.val (D.piPlus (reindex x)))
    (hMinus : ∀ u x, (aMinus u).val (D.piMinus x) = u.val (D.piMinus (reindex x)))
    (u : D.plus) : sameLabel D (aPlus u) = aMinus (sameLabel D u) := by
  apply minus_ext D
  intro x
  rw [sameLabel_trace, hPlus, hMinus, sameLabel_trace]

/-- Literal common positive-field square; powers can be substituted without
changing T or the chosen unipotent character. -/
theorem original_field_equivariant
    (fieldB : B → B) (fieldPlus : Cplus → Cplus) (fieldMinus : Cminus → Cminus)
    (hSquarePlus : ∀ x, D.piPlus (fieldB x) = fieldPlus (D.piPlus x))
    (hSquareMinus : ∀ x, D.piMinus (fieldB x) = fieldMinus (D.piMinus x))
    (aPlus : D.plus → D.plus) (aMinus : D.minus → D.minus)
    (hPlus : ∀ u x, (aPlus u).val x = u.val (fieldPlus x))
    (hMinus : ∀ u x, (aMinus u).val x = u.val (fieldMinus x))
    (u : D.plus) : sameLabel D (aPlus u) = aMinus (sameLabel D u) := by
  apply original_reindex_equivariant D fieldB aPlus aMinus
  · intro v x
    rw [hPlus, hSquarePlus]
  · intro v x
    rw [hMinus, hSquareMinus]

/-- Apply the SAME factor reindexing to each pair of matching rational
normalizer lifts. No homomorphic choice of lifts is made. -/
theorem original_matched_normalizer_equivariant
    {P M A : Type*} (qPlus : P → A) (qMinus : M → A)
    (actPlus : P → D.plus → D.plus) (actMinus : M → D.minus → D.minus)
    (reindex : ∀ a b, qPlus a = qMinus b → B → B)
    (hPlus : ∀ a b h u x,
      (actPlus a u).val (D.piPlus x) = u.val (D.piPlus (reindex a b h x)))
    (hMinus : ∀ a b h u x,
      (actMinus b u).val (D.piMinus x) = u.val (D.piMinus (reindex a b h x)))
    (a : P) (b : M) (h : qPlus a = qMinus b) (u : D.plus) :
    sameLabel D (actPlus a u) = actMinus b (sameLabel D u) :=
  original_reindex_equivariant D (reindex a b h) (actPlus a) (actMinus b)
    (hPlus a b h) (hMinus a b h) u

set_option pp.maxSteps 20000 in
#check Source
set_option pp.maxSteps 20000 in
#check Source.mk
set_option pp.maxSteps 20000 in
#check sameLabel
set_option pp.maxSteps 20000 in
#check sameLabel_trace
set_option pp.maxSteps 20000 in
#check original_coefficient_equivariant
set_option pp.maxSteps 20000 in
#check original_reindex_equivariant
set_option pp.maxSteps 20000 in
#check original_field_equivariant
set_option pp.maxSteps 20000 in
#check original_matched_normalizer_equivariant
end Feit.E8RealOddOriginalUnipotentTransportR50
