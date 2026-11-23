import Feit.OrdinaryUniformTorusLabelR6

/-! The literal two-colour source label on lambda*mu_(2k), with the first
staircase on lambda*mu_k. Both finite-level membership and weighted rank are
derived. This constructs scalar labels, not the geometric character rho. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteSourceTwoColourTorusR6
open Function BoundedPermutationOrbitsR3 BoundedOrbitFixedPointSumR3
open FiniteTorusCharacterFourierR3 OrdinaryUniformRootCosetR6 StaircaseYoungDiagramsR2

def rank (k a b : ℕ) : ℕ := k * ((staircase a).card + (staircase b).card)

theorem rank_eq (k a b : ℕ) :
    rank k a b = k * (a * (a + 1) / 2 + b * (b + 1) / 2) := by
  simp only [rank, StaircaseDimensionR3.staircase_card_eq]

theorem two_k_le_rank (k : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    2 * k ≤ rank k a b := by
  have hA := OrdinaryUniformTorusLabelR6.staircase_card_pos ha
  have hB := OrdinaryUniformTorusLabelR6.staircase_card_pos hb
  dsimp [rank]
  nlinarith

theorem rank_pos {k a b : ℕ} [NeZero k] (ha : 0 < a) (hb : 0 < b) :
    0 < rank k a b := (Nat.mul_pos (by decide : 0 < 2) (NeZero.pos k)).trans_le
      (two_k_le_rank k ha hb)

theorem staircase_ne_of_ne {a b : ℕ} (hab : a ≠ b) : staircase a ≠ staircase b := by
  intro he
  have h := congrArg (fun D : YoungDiagram => D.rowLen 0) he
  apply hab
  simpa only [staircase_rowLen, Nat.sub_zero] using h

variable {L : Type*} [Field L]

theorem small_subset_large (k : ℕ) (lam : Lˣ) : coset k lam ⊆ coset (2 * k) lam :=
  fun _ hx => rootsOfUnity_le_of_dvd (dvd_mul_left k 2) hx

variable (φ : MulAut Lˣ) (k : ℕ) [NeZero k] (lam : Lˣ)
  (hstable : Stable φ k lam)

include hstable in
theorem largeStable : Stable φ (2 * k) lam := by
  apply (stable_iff φ (2 * k) lam).mpr
  exact rootsOfUnity_le_of_dvd (dvd_mul_left k 2) ((stable_iff φ k lam).mp hstable)

def scalarColour (a b : ℕ) (x : Lˣ) : YoungDiagram :=
  if x ∈ coset k lam then staircase a else
    if x ∈ coset (2 * k) lam then staircase b else ⊥

/-- Descend using the already constructed actual uniform orbit labels. -/
def orbitLabel (a b d : ℕ) (o : Orbits (torusAutomorphism φ d).toEquiv) : YoungDiagram :=
  let small := OrdinaryUniformTorusLabelR6.orbitLabel φ k lam hstable a d o
  if small = ⊥ then
    OrdinaryUniformTorusLabelR6.orbitLabel φ (2 * k) lam (largeStable φ k lam hstable) b d o
  else small

theorem orbitLabel_mk (a b d : ℕ) (ha : 0 < a) (x : fixedTorus φ d) :
    orbitLabel φ k lam hstable a b d (Quotient.mk _ x) = scalarColour k lam a b x.val := by
  classical
  by_cases hx : x.val ∈ coset k lam
  · simp only [orbitLabel, OrdinaryUniformTorusLabelR6.orbitLabel_mk, if_pos hx,
      OrdinaryUniformTorusLabelR6.staircase_ne_bot ha, if_false, scalarColour]
  · simp only [orbitLabel, OrdinaryUniformTorusLabelR6.orbitLabel_mk, if_neg hx,
      if_true, scalarColour]

omit [NeZero k] in
theorem scalarColour_card_balance (a b : ℕ) (x : Lˣ) :
    (scalarColour k lam a b x).card +
        (if x ∈ coset k lam then (staircase b).card else 0) =
      (if x ∈ coset k lam then (staircase a).card else 0) +
        (if x ∈ coset (2 * k) lam then (staircase b).card else 0) := by
  classical
  by_cases hx : x ∈ coset k lam
  · simp only [scalarColour, if_pos hx, if_pos (small_subset_large k lam hx)]
  · by_cases hy : x ∈ coset (2 * k) lam <;> simp [scalarColour, hx, hy]

variable (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (h2kp : (2 * k).Coprime p)

include h2kp in
omit [NeZero k] in
theorem small_coprime : k.Coprime p := h2kp.coprime_dvd_left (dvd_mul_left k 2)

section CommonLevel
variable (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
  [Finite (fixedTorus φ (rank k a b).factorial)]
local instance torusFintype : Fintype (fixedTorus φ (rank k a b).factorial) := Fintype.ofFinite _
local instance orbitFintype :
    Fintype (Orbits (torusAutomorphism φ (rank k a b).factorial).toEquiv) := Fintype.ofFinite _
local instance boundedFinite :
    Finite (BoundedOrbits (torusAutomorphism φ (rank k a b).factorial).toEquiv (rank k a b)) :=
  Finite.of_injective Subtype.val Subtype.val_injective
local instance boundedFintype :
    Fintype (BoundedOrbits (torusAutomorphism φ (rank k a b).factorial).toEquiv (rank k a b)) :=
  Fintype.ofFinite _

include F p ψ in
private theorem indicator_sum (j : ℕ) [NeZero j] (hjp : j.Coprime p)
    (hs : Stable φ j lam) (hjn : j ≤ rank k a b) (w : ℕ) :
    (∑ x : fixedTorus φ (rank k a b).factorial,
      if x.val ∈ coset j lam then w else 0) = j * w := by
  classical
  let : Fintype (coset j lam) := Fintype.ofFinite _
  let e := toTorus φ j lam hs F p ψ hjp (rank k a b) hjn
  have he := Fintype.sum_of_injective e
    (toTorus_injective φ j lam hs F p ψ hjp (rank k a b) hjn)
    (fun _ : coset j lam => w)
    (fun x => if x.val ∈ coset j lam then w else 0)
    (by
      intro x hx
      have hm : x.val ∉ coset j lam := by
        intro hm
        exact hx ⟨⟨x.val, hm⟩, Subtype.ext rfl⟩
      exact if_neg hm)
    (by
      intro x
      change w = if x.val ∈ coset j lam then w else 0
      rw [if_pos x.property])
  rw [← he]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card, coset_card F p ψ j hjp lam]
  simp only [Nat.cast_id]

include hstable F p ψ h2kp ha hb in
theorem point_weighted_sum :
    (∑ x : fixedTorus φ (rank k a b).factorial, (scalarColour k lam a b x.val).card) =
      rank k a b := by
  classical
  have hsmall : k ≤ rank k a b := (by omega : k ≤ 2 * k).trans (two_k_le_rank k ha hb)
  have hsum := congrArg
    (fun f : fixedTorus φ (rank k a b).factorial → ℕ => ∑ x, f x)
    (funext (fun x : fixedTorus φ (rank k a b).factorial =>
      scalarColour_card_balance k lam a b x.val))
  simp only [Finset.sum_add_distrib] at hsum
  rw [indicator_sum φ k lam F p ψ a b k (small_coprime k p h2kp) hstable hsmall,
    indicator_sum φ k lam F p ψ a b k (small_coprime k p h2kp) hstable hsmall,
    indicator_sum φ k lam F p ψ a b (2 * k) h2kp
      (largeStable φ k lam hstable) (two_k_le_rank k ha hb)] at hsum
  have hfinish : k * (staircase a).card + 2 * k * (staircase b).card =
      rank k a b + k * (staircase b).card := by
    dsimp [rank]
    ring
  exact Nat.add_right_cancel (hsum.trans hfinish)

include F p ψ h2kp ha hb in
theorem orbit_weighted_sum :
    (∑ o : Orbits (torusAutomorphism φ (rank k a b).factorial).toEquiv,
      orbitDegree (torusAutomorphism φ (rank k a b).factorial).toEquiv o *
        (orbitLabel φ k lam hstable a b (rank k a b).factorial o).card) = rank k a b := by
  classical
  calc
    _ = ∑ o : Orbits (torusAutomorphism φ (rank k a b).factorial).toEquiv,
        ∑ x : {x : fixedTorus φ (rank k a b).factorial // Quotient.mk _ x = o},
          (scalarColour k lam a b x.val.val).card := by
      apply Finset.sum_congr rfl
      intro o _
      rw [← orbit_fiber_card (torusAutomorphism φ (rank k a b).factorial).toEquiv o]
      have he (x : {x : fixedTorus φ (rank k a b).factorial // Quotient.mk _ x = o}) :
          scalarColour k lam a b x.val.val =
            orbitLabel φ k lam hstable a b (rank k a b).factorial o := by
        exact (orbitLabel_mk φ k lam hstable a b _ ha x.val).symm.trans
          (congrArg (orbitLabel φ k lam hstable a b (rank k a b).factorial) x.property)
      simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.card_eq_fintype_card, Nat.cast_id]
    _ = ∑ x : fixedTorus φ (rank k a b).factorial, (scalarColour k lam a b x.val).card :=
      Fintype.sum_fiberwise
        (fun x : fixedTorus φ (rank k a b).factorial =>
          (Quotient.mk _ x : Orbits (torusAutomorphism φ (rank k a b).factorial).toEquiv))
        (fun x => (scalarColour k lam a b x.val).card)
    _ = _ := point_weighted_sum φ k lam hstable F p ψ h2kp a b ha hb

include F p ψ h2kp ha hb in
omit [Finite (fixedTorus φ (rank k a b).factorial)] in
theorem supported_degree_bounds (o : Orbits (torusAutomorphism φ (rank k a b).factorial).toEquiv)
    (ho : (orbitLabel φ k lam hstable a b (rank k a b).factorial o).card ≠ 0) :
    0 < orbitDegree (torusAutomorphism φ (rank k a b).factorial).toEquiv o ∧
      orbitDegree (torusAutomorphism φ (rank k a b).factorial).toEquiv o ≤ rank k a b := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep o
  have hx : x.val ∈ coset (2 * k) lam := by
    by_contra hn
    have hs : x.val ∉ coset k lam := fun hs => hn (small_subset_large k lam hs)
    rw [orbitLabel_mk φ k lam hstable a b _ ha] at ho
    simp only [scalarColour, if_neg hs, if_neg hn] at ho
    exact ho rfl
  rw [orbitDegree_mk, OrdinaryUniformTorusLabelR6.torus_minimalPeriod]
  have hx := coset_period_bounds φ (2 * k) lam (largeStable φ k lam hstable)
    F p ψ h2kp ⟨x.val, hx⟩
  exact ⟨hx.1, hx.2.trans (two_k_le_rank k ha hb)⟩

include F p ψ h2kp ha hb in
theorem bounded_weighted_sum :
    (∑ o : BoundedOrbits (torusAutomorphism φ (rank k a b).factorial).toEquiv (rank k a b),
      degree (torusAutomorphism φ (rank k a b).factorial).toEquiv o *
        (orbitLabel φ k lam hstable a b (rank k a b).factorial o.val).card) = rank k a b := by
  classical
  let emb : BoundedOrbits (torusAutomorphism φ (rank k a b).factorial).toEquiv (rank k a b) ↪
      Orbits (torusAutomorphism φ (rank k a b).factorial).toEquiv :=
    ⟨Subtype.val, Subtype.val_injective⟩
  calc
    _ = ∑ o : Orbits (torusAutomorphism φ (rank k a b).factorial).toEquiv,
        orbitDegree (torusAutomorphism φ (rank k a b).factorial).toEquiv o *
          (orbitLabel φ k lam hstable a b (rank k a b).factorial o).card := by
      apply Fintype.sum_of_injective emb emb.injective
      · intro o ho
        have hz : (orbitLabel φ k lam hstable a b (rank k a b).factorial o).card = 0 := by
          by_contra hn
          exact ho ⟨⟨o, supported_degree_bounds φ k lam hstable F p ψ h2kp a b ha hb o hn⟩, rfl⟩
        rw [hz, mul_zero]
      · intro o
        rfl
    _ = _ := orbit_weighted_sum φ k lam hstable F p ψ h2kp a b ha hb

def labels : SourceScalarDualOrbitsR5.ScalarLabels L φ (rank k a b).factorial (rank k a b) :=
  ⟨fun o => orbitLabel φ k lam hstable a b (rank k a b).factorial o.val,
    bounded_weighted_sum φ k lam hstable F p ψ h2kp a b ha hb⟩

theorem labels_apply (o : BoundedOrbits (torusAutomorphism φ (rank k a b).factorial).toEquiv
    (rank k a b)) (x : fixedTorus φ (rank k a b).factorial) (hx : Quotient.mk _ x = o.val) :
    (labels φ k lam hstable F p ψ h2kp a b ha hb).val o = scalarColour k lam a b x.val := by
  change orbitLabel φ k lam hstable a b (rank k a b).factorial o.val = _
  rw [← hx, orbitLabel_mk φ k lam hstable a b _ ha]

def supportPoint (x : coset (2 * k) lam) :
    BoundedPoints (torusAutomorphism φ (rank k a b).factorial).toEquiv (rank k a b) := by
  refine ⟨toTorus φ (2 * k) lam (largeStable φ k lam hstable) F p ψ h2kp
    (rank k a b) (two_k_le_rank k ha hb) x, ?_⟩
  rw [OrdinaryUniformTorusLabelR6.torus_minimalPeriod]
  have hx := coset_period_bounds φ (2 * k) lam (largeStable φ k lam hstable) F p ψ h2kp x
  exact ⟨hx.1, hx.2.trans (two_k_le_rank k ha hb)⟩

omit [Finite (fixedTorus φ (rank k a b).factorial)] in
@[simp] theorem supportPoint_val (x : coset (2 * k) lam) :
    (supportPoint φ k lam hstable F p ψ h2kp a b ha hb x).val.val = x.val := rfl

end CommonLevel
end Feit.FiniteSourceTwoColourTorusR6
