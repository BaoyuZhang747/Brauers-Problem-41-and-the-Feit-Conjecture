import Feit.ScalarLabelWeightedSupportR6
import Feit.FiniteSourceTwoColourTranslateR6
import Feit.WeightedStaircaseSupportR6

/-! Literal source profiles imply the actual branch applicability conditions.
The full weighted scalar stabilizer is computed, rather than supplied.
The original lambda is retained; the unequal graph parameter is lambda^2.
Source: unequal_staircases.tex12--38, uniform_staircases.tex10--30. -/

noncomputable section
open scoped Classical
namespace Feit.ScalarStaircaseFamilyApplicabilityR6
open StaircaseYoungDiagramsR2 OrdinaryUniformRootCosetR6
open WeightedScalarStabilizerR6 ScalarGraphFixedCosetsR6
open FiniteSourceTwoColourTorusR6

variable {L : Type*} [Field L]

theorem uniform_stabilizer (k : ℕ) (c : Lˣ) (a : ℕ) (ha : 0<a) :
    stabilizer (fun x => (if x∈coset k c then staircase a else (⊥ : YoungDiagram)).card)=
      rootsOfUnity k L := by
  have he : (fun x => (if x∈coset k c then staircase a else (⊥ : YoungDiagram)).card)=
      (fun x => if x∈coset k c then (staircase a).card else 0) := by
    funext x; split <;> rfl
  rw [he]
  exact stabilizer_constant_coset _ c _ (OrdinaryUniformTorusLabelR6.staircase_card_pos ha).ne'

theorem uniform_support (k : ℕ) (c : Lˣ) (a : ℕ) (ha : 0<a) :
    support (fun x => (if x∈coset k c then staircase a else (⊥ : YoungDiagram)).card)=coset k c := by
  ext x
  change (if x∈coset k c then staircase a else (⊥ : YoungDiagram)).card≠0 ↔ _
  by_cases hx : x∈coset k c
  · simpa only [hx,if_true,iff_true] using (OrdinaryUniformTorusLabelR6.staircase_card_pos ha).ne'
  · simp only [hx,if_false,show (⊥:YoungDiagram).card=0 from rfl,ne_eq,not_true_eq_false]

theorem colour_card_first_iff (k : ℕ) (c : Lˣ) (a b : ℕ)
    (ha : 0<a) (hab : a≠b) (x : Lˣ) :
    (scalarColour k c a b x).card=(staircase a).card ↔ x∈coset k c := by
  have hne : (staircase b).card≠(staircase a).card := by
    intro he
    exact hab (WeightedStaircaseSupportR6.staircase_card_injective he).symm
  have hpos := OrdinaryUniformTorusLabelR6.staircase_card_pos ha
  by_cases hx : x∈coset k c
  · simp [scalarColour,hx]
  · by_cases hy : x∈coset (2*k) c <;>
      simp [scalarColour,hx,hy,hne,show (⊥:YoungDiagram).card=0 from rfl,
        show (0:ℕ)≠(staircase a).card by omega]

theorem unequal_stabilizer (k : ℕ) (c : Lˣ) (a b : ℕ)
    (ha : 0<a) (hab : a≠b) :
    stabilizer (fun x => (scalarColour k c a b x).card)=rootsOfUnity k L := by
  ext u
  constructor
  · intro hu
    have hc := ScalarCosetStabilizerR3.self_mem_support (rootsOfUnity k L) c
    have he : (scalarColour k c a b (u*c)).card=(staircase a).card :=
      (hu c).trans ((colour_card_first_iff k c a b ha hab c).mpr hc)
    have hm := (colour_card_first_iff k c a b ha hab (u*c)).mp he
    simpa [coset,ScalarCosetStabilizerR3.support,mul_comm,mul_left_comm,mul_assoc] using hm
  · intro hu x
    have hsmall := FiniteSourceUniformStabilizerR6.scalar_mul_mem_support_iff
      (rootsOfUnity k L) c u x hu
    have hlarge := FiniteSourceUniformStabilizerR6.scalar_mul_mem_support_iff
      (rootsOfUnity (2*k) L) c u x
      (rootsOfUnity_le_of_dvd (dvd_mul_left k 2) hu)
    simp only [scalarColour,hsmall,hlarge]

theorem unequal_support (k : ℕ) (c : Lˣ) (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    support (fun x => (scalarColour k c a b x).card)=coset (2*k) c := by
  ext x
  change (scalarColour k c a b x).card≠0 ↔ _
  by_cases hx : x∈coset k c
  · simp only [scalarColour,if_pos hx,small_subset_large k c hx,iff_true]
    exact (OrdinaryUniformTorusLabelR6.staircase_card_pos ha).ne'
  · by_cases hy : x∈coset (2*k) c
    · simpa only [scalarColour,if_neg hx,hy,if_true,iff_true] using
        (OrdinaryUniformTorusLabelR6.staircase_card_pos hb).ne'
    · simp only [scalarColour,if_neg hx,hy,if_false,show (⊥:YoungDiagram).card=0 from rfl,ne_eq,not_true_eq_false]

theorem graph_fixed_double_coset (k : ℕ) (c x : Lˣ) (hx : x∈coset (2*k) c) :
    graphFixed (rootsOfUnity k L) (c^2) x := by
  have hh : (c⁻¹*x)^(2*k)=1 := (mem_rootsOfUnity _ _).mp hx
  have he : x⁻¹*(c^2*x⁻¹)=((c⁻¹*x)^2)⁻¹ := by
    simp only [pow_two,mul_inv_rev,inv_inv]
    ac_rfl
  change x⁻¹*(c^2*x⁻¹)∈rootsOfUnity k L
  rw [mem_rootsOfUnity,he,inv_pow,← pow_mul,hh,inv_one]

variable (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) (psi : SourceFiniteFieldConventionR5.Convention L p)

include F psi

theorem roots_card (k : ℕ) [NeZero k] (hkp : k.Coprime p) :
    Nat.card (rootsOfUnity k L)=k := by
  rw [Nat.card_congr (SourceFiniteFieldConventionR5.rootsEquiv F L p psi k (NeZero.pos k) hkp).toEquiv]
  exact Complex.card_rootsOfUnity k

theorem exists_second_coset (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p) (c : Lˣ) :
    ∃ e : Lˣ,e∈coset (2*k) c ∧ e∉coset k c := by
  by_contra h
  have he : coset (2*k) c=coset k c := by
    apply Set.Subset.antisymm
    · intro x hx
      by_contra hn
      exact h ⟨x,hx,hn⟩
    · exact small_subset_large k c
  have hcard := congrArg (fun s : Set Lˣ => Nat.card s) he
  have hkp := h2kp.coprime_dvd_left (dvd_mul_left k 2)
  rw [coset_card F p psi (2*k) h2kp c,coset_card F p psi k hkp c] at hcard
  have hk := NeZero.pos k
  omega

open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
variable (phi : MulAut Lˣ) (d n : ℕ) [Finite (fixedTorus phi d)]

theorem uniform_applicability (lam : ScalarLabels L phi d n)
    (k : ℕ) [NeZero k] (hkp : k.Coprime p) (c : Lˣ) (a : ℕ) (ha : 0<a)
    (hlabel : pointLabel L phi d n lam=fun x => if x∈coset k c then staircase a else ⊥) :
    stabilizer (weight L phi d n lam)=rootsOfUnity k L ∧
    Nat.card (stabilizer (weight L phi d n lam))=k ∧
    c∈support (weight L phi d n lam) ∧
    (∀x∈support (weight L phi d n lam),c⁻¹*x∈stabilizer (weight L phi d n lam)) := by
  have hw : weight L phi d n lam=(fun x => (if x∈coset k c then staircase a else (⊥:YoungDiagram)).card) :=
    congrArg (fun f : Lˣ → YoungDiagram => fun x => (f x).card) hlabel
  rw [hw,uniform_stabilizer k c a ha,uniform_support k c a ha]
  exact ⟨rfl,roots_card F p psi k hkp,ScalarCosetStabilizerR3.self_mem_support _ _,fun _ hx => hx⟩

theorem unequal_applicability (lam : ScalarLabels L phi d n)
    (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p) (c : Lˣ) (a b : ℕ)
    (hb : 0<b) (hba : b<a)
    (hlabel : pointLabel L phi d n lam=scalarColour k c a b) :
    stabilizer (weight L phi d n lam)=rootsOfUnity k L ∧
    Nat.card (stabilizer (weight L phi d n lam))=k ∧
    c∈support (weight L phi d n lam) ∧
    (∃ e : Lˣ,e∈support (weight L phi d n lam) ∧ c⁻¹*e∉stabilizer (weight L phi d n lam)) ∧
    (∀x∈support (weight L phi d n lam),graphFixed (stabilizer (weight L phi d n lam)) (c^2) x) := by
  have ha := lt_trans hb hba
  have hw : weight L phi d n lam=(fun x => (scalarColour k c a b x).card) :=
    congrArg (fun f : Lˣ → YoungDiagram => fun x => (f x).card) hlabel
  rw [hw,unequal_stabilizer k c a b ha (Ne.symm (Nat.ne_of_lt hba)),unequal_support k c a b ha hb]
  obtain ⟨e,he,hne⟩ := exists_second_coset F p psi k h2kp c
  exact ⟨rfl,roots_card F p psi k (h2kp.coprime_dvd_left (dvd_mul_left k 2)),
    ScalarCosetStabilizerR3.self_mem_support _ _,⟨e,he,hne⟩,
    fun x hx => graph_fixed_double_coset k c x hx⟩

end Feit.ScalarStaircaseFamilyApplicabilityR6
