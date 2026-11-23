import Feit.ConductorWidthUnitaryVIso
import Feit.ConductorWidthUnitaryAnisotropic
import Mathlib.GroupTheory.GroupAction.Quotient

/-! The actual GU3 action has exactly q+1 vector orbits: zero, nonzero
isotropic vectors, and one orbit for every nonzero base-field norm. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidthUnitary
open ConductorWidthUnitaryHeisenberg

variable (q : ℕ) [Fact q.Prime]

instance naturalVectorAction : MulAction (GU3 q) (NaturalSpace q) where
  smul g v := operator q g v
  one_smul v := by change operator q 1 v = v; rw [map_one]; rfl
  mul_smul g h v := by change operator q (g*h) v = operator q g (operator q h v); rw [map_mul]; rfl

theorem naturalVector_smul (g : GU3 q) (v : NaturalSpace q) : g • v = operator q g v := rfl

theorem operator_eq_zero_iff (g : GU3 q) (v : NaturalSpace q) :
    operator q g v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have he := congrArg (operator q g⁻¹) h
    change (operator q g⁻¹ * operator q g) v = operator q g⁻¹ 0 at he
    rw [← map_mul, inv_mul_cancel, map_one, map_zero] at he
    exact he
  · rintro rfl
    exact map_zero _

def vectorLabel (v : NaturalSpace q) : Option (ZMod q) :=
  if v = 0 then none else some (vectorNorm q v)

theorem vectorLabel_operator (g : GU3 q) (v : NaturalSpace q) :
    vectorLabel q (operator q g v) = vectorLabel q v := by
  simp only [vectorLabel, operator_eq_zero_iff, vectorNorm_operator]

theorem vectorLabel_surjective : Function.Surjective (vectorLabel q) := by
  intro a
  cases a with
  | none => exact ⟨0, by simp [vectorLabel]⟩
  | some a =>
    obtain ⟨v, hv, hn⟩ := exists_nonzero_vectorNorm q a
    exact ⟨v, by simp [vectorLabel, hv, hn]⟩

theorem vectorLabel_eq_iff (hq : Admissible q) (v w : NaturalSpace q) :
    vectorLabel q v = vectorLabel q w ↔ ∃ g : GU3 q, operator q g v = w := by
  constructor
  · intro he
    by_cases hv : v = 0
    · have hw : w = 0 := by
        by_contra hw
        simp [vectorLabel, hv, hw] at he
      exact ⟨1, by subst v; subst w; simp⟩
    · have hw : w ≠ 0 := by
        intro hw
        simp [vectorLabel, hv, hw] at he
      have hn : vectorNorm q v = vectorNorm q w := by
        simpa only [vectorLabel, if_neg hv, if_neg hw, Option.some.injEq] using he
      have hs : standardValue q v = standardValue q w := by
        rw [← vectorNorm_spec, ← vectorNorm_spec, hn]
      by_cases hz : standardValue q v = 0
      · exact exists_zero_norm_transporter q hq v w hv hw hz (hs.symm.trans hz)
      · exact exists_nonzero_norm_transporter q hq v w hs hz
  · rintro ⟨g, rfl⟩
    exact (vectorLabel_operator q g v).symm

abbrev VectorOrbits := Quotient (MulAction.orbitRel (GU3 q) (NaturalSpace q))

def orbitLabel : VectorOrbits q → Option (ZMod q) :=
  Quotient.lift (vectorLabel q) (by
    intro v w h
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp h
    change operator q g w = v at hg
    rw [← hg, vectorLabel_operator])

def vectorOrbitEquiv (hq : Admissible q) : VectorOrbits q ≃ Option (ZMod q) :=
  Equiv.ofBijective (orbitLabel q) ⟨by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro v w he
    apply Quotient.sound
    obtain ⟨g, hg⟩ := (vectorLabel_eq_iff q hq w v).mp he.symm
    exact MulAction.mem_orbit_iff.mpr ⟨g, hg⟩,
    by
      intro a
      obtain ⟨v, hv⟩ := vectorLabel_surjective q a
      exact ⟨Quotient.mk _ v, hv⟩⟩

theorem vectorOrbits_card (hq : Admissible q) : Nat.card (VectorOrbits q) = q + 1 := by
  rw [Nat.card_congr (vectorOrbitEquiv q hq)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]

local instance vectorOrbitGroupFinite : Fintype (GU3 q) := Fintype.ofFinite _
local instance vectorOrbitSpaceFinite : Fintype (NaturalSpace q) := Fintype.ofFinite _
local instance vectorOrbitQuotientFinite : Fintype (VectorOrbits q) := Fintype.ofFinite _

theorem sum_fixed_vectors (hq : Admissible q) :
    (∑ g : GU3 q, Nat.card {v : NaturalSpace q // operator q g v = v}) =
      (q + 1) * Nat.card (GU3 q) := by
  have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (GU3 q) (NaturalSpace q)
  have hb' : (∑ g : GU3 q, Nat.card (MulAction.fixedBy (NaturalSpace q) g)) =
      Nat.card (VectorOrbits q) * Nat.card (GU3 q) := by
    simpa only [Nat.card_eq_fintype_card] using hb
  rw [vectorOrbits_card q hq] at hb'
  convert hb' using 1
  apply Finset.sum_congr rfl
  intro g _
  apply Nat.card_congr
  exact { toFun := fun v => ⟨v.val, v.property⟩
          invFun := fun v => ⟨v.val, v.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }

end Feit.ConductorWidthUnitary
