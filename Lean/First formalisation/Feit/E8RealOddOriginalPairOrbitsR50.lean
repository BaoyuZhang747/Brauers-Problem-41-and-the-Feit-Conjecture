import Feit.E8RealOddOriginalUnipotentTransportR50
import Feit.LinearCharacterGalois

/-! The same original real-odd pair orbits. Central-series disjointness
first separates the parameter; the nonzero linear factor then separates
the actual unipotent character. Both quotient surjections and the native
common-factor reindexing identify the two existential orbits. No section,
induced-character return, or equality of the two Jordan families is input. -/

noncomputable section
namespace Feit.E8RealOddOriginalPairOrbitsR50
open E8RealOddOriginalUnipotentTransportR50

variable {Cplus Cminus B : Type*}
  [Group Cplus] [Group Cminus] [Group B] [Finite Cminus]
  (D : Source Cplus Cminus B) (T : Type*)

/-- The universal central-parameter series dictionary on the same lower
group. Membership is supplied for every actual unipotent label; uniqueness
of a twisted pair and the orbit comparison are derived below. -/
structure CentralSeries where
  epsilon : T → Cminus →* ℂˣ
  series : T → Set (Irr Cminus)
  member : ∀ t (v : D.minus), v.val.twist (epsilon t) ∈ series t
  disjoint : ∀ t t' chi, chi ∈ series t → chi ∈ series t' → t = t'

variable {T} (S : CentralSeries D T)

theorem original_twisted_pair_eq (t t' : T) (v v' : D.minus) :
    v.val.twist (S.epsilon t) = v'.val.twist (S.epsilon t') ↔
      t = t' ∧ v = v' := by
  constructor
  · intro h
    have ht : t = t' := S.disjoint t t' (v.val.twist (S.epsilon t))
      (S.member t v) (by rw [h]; exact S.member t' v')
    refine ⟨ht, ?_⟩
    subst t'
    apply Subtype.ext
    apply Irr.ext
    intro c
    have hv := congrArg (fun chi : Irr Cminus => chi c) h
    simp only [Irr.twist_apply] at hv
    exact mul_left_cancel₀ (Units.ne_zero _) hv
  · rintro ⟨rfl, rfl⟩
    rfl

variable {P M A : Type*}
  (qPlus : P → A) (qMinus : M → A)
  (hqPlus : Function.Surjective qPlus) (hqMinus : Function.Surjective qMinus)
  (movePlus : P → T → T) (moveMinus : M → T → T)
  (actPlus : P → D.plus → D.plus) (actMinus : M → D.minus → D.minus)
  (hmove : ∀ a b, qPlus a = qMinus b → ∀ t, movePlus a t = moveMinus b t)
  (reindex : ∀ a b, qPlus a = qMinus b → B → B)
  (hPlus : ∀ a b h u x,
    (actPlus a u).val (D.piPlus x) = u.val (D.piPlus (reindex a b h x)))
  (hMinus : ∀ a b h u x,
    (actMinus b u).val (D.piMinus x) = u.val (D.piMinus (reindex a b h x)))

include hqPlus hqMinus hmove reindex hPlus hMinus in
/-- The labels may be the actual coefficient and field transforms. They
are fixed before the matching normalizer witnesses are selected. -/
theorem original_pair_orbits (tSigma tField : T) (uSigma uField : D.plus) :
    (∃ a : P, tSigma = movePlus a tField ∧ uSigma = actPlus a uField) ↔
      ∃ b : M,
        (sameLabel D uSigma).val.twist (S.epsilon tSigma) =
          (actMinus b (sameLabel D uField)).val.twist
            (S.epsilon (moveMinus b tField)) := by
  constructor
  · rintro ⟨a, ht, hu⟩
    obtain ⟨b, hb⟩ := hqMinus (qPlus a)
    refine ⟨b, (original_twisted_pair_eq D S _ _ _ _).mpr ⟨?_, ?_⟩⟩
    · exact ht.trans (hmove a b hb.symm tField)
    · rw [hu]
      exact original_matched_normalizer_equivariant D qPlus qMinus actPlus actMinus
        reindex hPlus hMinus a b hb.symm uField
  · rintro ⟨b, hb⟩
    obtain ⟨ht, hu⟩ := (original_twisted_pair_eq D S _ _ _ _).mp hb
    obtain ⟨a, ha⟩ := hqPlus (qMinus b)
    refine ⟨a, ht.trans (hmove a b ha tField).symm, ?_⟩
    apply (sameLabel D).injective
    exact hu.trans (original_matched_normalizer_equivariant D qPlus qMinus
      actPlus actMinus reindex hPlus hMinus a b ha uField).symm

set_option pp.maxSteps 20000 in
#check CentralSeries
set_option pp.maxSteps 20000 in
#check CentralSeries.mk
set_option pp.maxSteps 20000 in
#check original_twisted_pair_eq
set_option pp.maxSteps 20000 in
#check original_pair_orbits

end Feit.E8RealOddOriginalPairOrbitsR50
