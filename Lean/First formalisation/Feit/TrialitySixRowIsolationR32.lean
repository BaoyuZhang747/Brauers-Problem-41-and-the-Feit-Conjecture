import Feit.TrialityFourConstituentsR32
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Nat.Prime.Basic

/-! The six published connected-centralizer root rows on the original rational
semisimple classes. Rank means semisimple rank. Genuine Levi containment and
the literal J1 parameter dictionary are source data; isolation, parity, and
selection of the prescribed character are deductions. -/
noncomputable section
namespace Feit.TrialitySixRowIsolationR32
set_option Elab.async false

inductive Row where
  | J0 | J1 | J2 | J3 | J4 | J5

def rowRank : Row → ℕ
  | .J0 => 4 | .J1 => 4 | .J2 => 3 | .J3 => 2 | .J4 => 1 | .J5 => 0

/-- Actual connected centralizers and algebraic Levis, with semisimple ranks. -/
structure Geometry (C G : Type*) [Group G] where
  identityClass : C
  row : C → Row
  identity_row : ∀ c, row c = .J0 ↔ c = identityClass
  connectedCentralizer : C → Subgroup G
  Levi : Set (Subgroup G)
  semisimpleRank : Subgroup G → ℕ
  centralizer_rank : ∀ c, semisimpleRank (connectedCentralizer c) = rowRank (row c)
  rank_le : ∀ c L, L ∈ Levi → connectedCentralizer c ≤ L →
    semisimpleRank (connectedCentralizer c) ≤ semisimpleRank L
  proper_rank : ∀ L, L ∈ Levi → L ≠ ⊤ → semisimpleRank L < 4
  proper_J2 : ∀ c, row c = .J2 →
    ∃ L, L ∈ Levi ∧ L ≠ ⊤ ∧ connectedCentralizer c ≤ L
  proper_J3 : ∀ c, row c = .J3 →
    ∃ L, L ∈ Levi ∧ L ≠ ⊤ ∧ connectedCentralizer c ≤ L
  proper_J4 : ∀ c, row c = .J4 →
    ∃ L, L ∈ Levi ∧ L ≠ ⊤ ∧ connectedCentralizer c ≤ L
  proper_J5 : ∀ c, row c = .J5 →
    ∃ L, L ∈ Levi ∧ L ≠ ⊤ ∧ connectedCentralizer c ≤ L

variable {C G : Type*} [Group G] (D : Geometry C G)

def Isolated (c : C) : Prop :=
  ¬ ∃ L, L ∈ D.Levi ∧ L ≠ ⊤ ∧ D.connectedCentralizer c ≤ L

theorem row_J1_nonidentity (c : C) (hc : D.row c = .J1) : c ≠ D.identityClass := by
  intro hi
  have h0 := (D.identity_row c).mpr hi
  rw [hc] at h0
  cases h0

theorem row_J1_isolated (c : C) (hc : D.row c = .J1) : Isolated D c := by
  rintro ⟨L, hL, hproper, hcontain⟩
  have hle := D.rank_le c L hL hcontain
  have hlt := D.proper_rank L hL hproper
  rw [D.centralizer_rank, hc] at hle
  change 4 ≤ D.semisimpleRank L at hle
  omega

theorem nonidentity_isolated_iff (c : C) (hc : c ≠ D.identityClass) :
    Isolated D c ↔ D.row c = .J1 := by
  constructor
  · intro hi
    cases hr : D.row c with
    | J0 => exact (hc ((D.identity_row c).mp hr)).elim
    | J1 => rfl
    | J2 => exact (hi (D.proper_J2 c hr)).elim
    | J3 => exact (hi (D.proper_J3 c hr)).elim
    | J4 => exact (hi (D.proper_J4 c hr)).elim
    | J5 => exact (hi (D.proper_J5 c hr)).elim
  · exact row_J1_isolated D c

def Parameter (K : Type*) [Field K] := {t : K // t ^ 2 = 1 ∧ t ≠ 1}

/-- The J1 equivalence uses the SAME original classes and representative coroot coordinates. -/
structure Parameters (K : Type*) [Field K] where
  equiv : {c : C // D.row c = .J1} ≃ Parameter K
  coordinates : {c : C // D.row c = .J1} → Fin 4 → K
  coordinates_eq : ∀ c i, coordinates c i = if i = 1 then 1 else (equiv c).val

variable {K : Type*} [Field K] (P : Parameters D K)

theorem parameter_eq_neg_one (t : Parameter K) : t.val = -1 :=
  (sq_eq_one_iff.mp t.property.1).resolve_left t.property.2

def negativeParameter (hK : ringChar K ≠ 2) : Parameter K :=
  ⟨-1, neg_one_sq, Ring.neg_one_ne_one_of_char_ne_two hK⟩

def s2 (hK : ringChar K ≠ 2) : C :=
  (P.equiv.symm (negativeParameter hK)).val

theorem s2_coordinates (hK : ringChar K ≠ 2) (i : Fin 4) :
    P.coordinates (P.equiv.symm (negativeParameter hK)) i =
      if i = 1 then 1 else (-1 : K) := by
  rw [P.coordinates_eq, P.equiv.apply_symm_apply]
  rfl

theorem isolated_class_eq_s2 (hK : ringChar K ≠ 2) (c : C)
    (hc : c ≠ D.identityClass) (hi : Isolated D c) : c = s2 D P hK := by
  let x : {c : C // D.row c = .J1} := ⟨c, (nonidentity_isolated_iff D c hc).mp hi⟩
  have ht : P.equiv x = negativeParameter hK :=
    Subtype.ext (parameter_eq_neg_one (P.equiv x))
  have hx : x = P.equiv.symm (negativeParameter hK) := by
    apply P.equiv.injective
    simpa only [P.equiv.apply_symm_apply] using ht
  exact congrArg Subtype.val hx

include P in
theorem unique_nonidentity_isolated (hK : ringChar K ≠ 2) :
    ∃! c, c ≠ D.identityClass ∧ Isolated D c := by
  have hr : D.row (s2 D P hK) = .J1 := (P.equiv.symm (negativeParameter hK)).property
  refine ⟨s2 D P hK, ⟨row_J1_nonidentity D _ hr, row_J1_isolated D _ hr⟩, ?_⟩
  intro c hc
  exact isolated_class_eq_s2 D P hK c hc.1 hc.2

include P in
theorem no_nonidentity_isolated_of_char_two (hK : ringChar K = 2)
    (c : C) (hc : c ≠ D.identityClass) : ¬ Isolated D c := by
  intro hi
  let t := P.equiv ⟨c, (nonidentity_isolated_iff D c hc).mp hi⟩
  exact t.property.2 ((parameter_eq_neg_one t).trans (neg_one_eq_one_iff.mpr hK))

include P in
theorem no_nonidentity_isolated_of_even (p f : ℕ) [CharP K p]
    (hp : p.Prime) (hq : Even (p ^ f)) (c : C) (hc : c ≠ D.identityClass) :
    ¬ Isolated D c := by
  apply no_nonidentity_isolated_of_char_two D P ?_ c hc
  rw [ringChar.eq K p]
  rcases hp.eq_two_or_odd' with h | h
  · exact h
  · exact ((Nat.not_odd_iff_even.mpr hq) (show Odd (p ^ f) from h.pow)).elim

theorem char_ne_two_of_odd (p f : ℕ) [CharP K p] (hf : 0 < f)
    (hq : Odd (p ^ f)) : ringChar K ≠ 2 := by
  rw [ringChar.eq K p]
  intro hp
  have ho := (Nat.odd_pow_iff (Nat.ne_of_gt hf)).mp hq
  rw [hp] at ho
  norm_num [Nat.odd_iff] at ho

include P in
theorem unique_nonidentity_isolated_of_odd (p f : ℕ) [CharP K p]
    (hf : 0 < f) (hq : Odd (p ^ f)) :
    ∃! c, c ≠ D.identityClass ∧ Isolated D c :=
  unique_nonidentity_isolated D P (char_ne_two_of_odd p f hf hq)

/-- Canonical series coverage selects the prescribed character, not a degree replacement. -/
theorem unique_character_index_of_odd {S : Type*} [Group S] [Finite S]
    (p f : ℕ) [CharP K p] (hp : p.Prime) (hf : 0 < f) (hq : Odd (p ^ f))
    (Series : C → Set (Irr S)) (chi : Fin 4 → Irr S)
    (hdegree : ∀ i, (chi i).degree = TrialityFourConstituentsR32.degree (p ^ f) i)
    (hseries : Series (s2 D P (char_ne_two_of_odd p f hf hq)) = Set.range chi)
    (c : C) (hc : c ≠ D.identityClass) (hi : Isolated D c)
    (psi : Irr S) (hpsi : psi ∈ Series c) : ∃! i, chi i = psi := by
  have hq3 : 3 ≤ p ^ f := by
    have hgt := one_lt_pow' hp.one_lt (Nat.ne_of_gt hf)
    have hmod := Nat.odd_iff.mp hq
    omega
  have he := isolated_class_eq_s2 D P (char_ne_two_of_odd p f hf hq) c hc hi
  rw [he, hseries] at hpsi
  obtain ⟨i, hi⟩ := hpsi
  refine ⟨i, hi, ?_⟩
  intro j hj
  exact TrialityFourConstituentsR32.character_injective (p ^ f) hq3 chi hdegree
    (hj.trans hi.symm)

#check nonidentity_isolated_iff
#check no_nonidentity_isolated_of_even
#check unique_nonidentity_isolated_of_odd
#check unique_character_index_of_odd
end Feit.TrialitySixRowIsolationR32
