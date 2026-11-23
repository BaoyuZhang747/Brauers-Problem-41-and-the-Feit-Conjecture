import Feit.OrdinaryUniformRootCosetR6

/-! The uniform staircase label on the genuine bounded scalar orbits in the
common factorial torus. Its weight is computed by the full orbit fibers of
the actual torus permutation and the actual k-point scalar coset. No orbit
allocation, finite-level membership or weighted-rank identity is assumed.
Source: uniform_staircases.tex 11--19; the actual character join is separate. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.OrdinaryUniformTorusLabelR6
open Function BoundedPermutationOrbitsR3 BoundedOrbitFixedPointSumR3
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
open OrdinaryUniformRootCosetR6 StaircaseYoungDiagramsR2

def rank (k a : ℕ) : ℕ := k * (staircase a).card

theorem rank_eq (k a : ℕ) : rank k a = k * (a * (a + 1) / 2) := by
  rw [rank, StaircaseDimensionR3.staircase_card_eq]

theorem staircase_card_pos {a : ℕ} (ha : 0 < a) : 0 < (staircase a).card := by
  rw [StaircaseInductionRestrictionR3.staircase_card]
  exact StaircaseDimensionR3.dimension_pos ha

theorem staircase_ne_bot {a : ℕ} (ha : 0 < a) : staircase a ≠ ⊥ := by
  intro h
  have hp := staircase_card_pos ha
  rw [h] at hp
  exact Nat.not_lt_zero _ hp

theorem k_le_rank (k : ℕ) {a : ℕ} (ha : 0 < a) : k ≤ rank k a :=
  Nat.le_mul_of_pos_right k (staircase_card_pos ha)

theorem rank_pos {k a : ℕ} [NeZero k] (ha : 0 < a) : 0 < rank k a :=
  Nat.mul_pos (NeZero.pos k) (staircase_card_pos ha)

variable {L : Type*} [Field L] (φ : MulAut Lˣ)
  (k : ℕ) [NeZero k] (lam : Lˣ) (hstable : Stable φ k lam) (a d : ℕ)

def pointLabel (x : fixedTorus φ d) : YoungDiagram :=
  if x.val ∈ coset k lam then staircase a else ⊥

include hstable in
theorem pointLabel_frobenius (x : fixedTorus φ d) :
    pointLabel φ k lam a d (torusAutomorphism φ d x) = pointLabel φ k lam a d x := by
  simp only [pointLabel, torusAutomorphism_val,
    mem_coset_frobenius_iff φ k lam hstable]

private theorem invariant_sameCycle {X Y : Type*} (f : Equiv.Perm X) (g : X → Y)
    (hg : ∀ x, g (f x) = g x) (x y : X) (hxy : f.SameCycle x y) : g y = g x := by
  have hi (z : X) : g (f.symm z) = g z := by
    simpa only [Equiv.apply_symm_apply] using (hg (f.symm z)).symm
  obtain ⟨z, rfl⟩ := hxy
  induction z using Int.induction_on with
  | zero => simp only [zpow_zero, Equiv.Perm.one_apply]
  | succ z ih =>
    rw [add_comm (z : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, hg, ih]
  | pred z ih =>
    rw [sub_eq_add_neg, add_comm (-(z : ℤ)) (-1), zpow_add, zpow_neg_one,
      Equiv.Perm.mul_apply]
    change g (f.symm _) = _
    rw [hi, ih]

def orbitLabel : Orbits (torusAutomorphism φ d).toEquiv → YoungDiagram :=
  Quotient.lift (pointLabel φ k lam a d) (fun x y hxy =>
    (invariant_sameCycle (torusAutomorphism φ d).toEquiv (pointLabel φ k lam a d)
      (pointLabel_frobenius φ k lam hstable a d) x y hxy).symm)

@[simp] theorem orbitLabel_mk (x : fixedTorus φ d) :
    orbitLabel φ k lam hstable a d (Quotient.mk _ x) =
      if x.val ∈ coset k lam then staircase a else ⊥ := rfl

theorem orbitLabel_out (o : Orbits (torusAutomorphism φ d).toEquiv) :
    orbitLabel φ k lam hstable a d o =
      if o.out.val ∈ coset k lam then staircase a else ⊥ := by
  conv_lhs => rw [← Quotient.out_eq o]
  rfl

theorem torus_minimalPeriod (x : fixedTorus φ d) :
    minimalPeriod (torusAutomorphism φ d).toEquiv x = minimalPeriod φ x.val := by
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro r
  constructor
  · intro h
    exact (torusAutomorphism_iterate_val φ d r x).symm.trans (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext ((torusAutomorphism_iterate_val φ d r x).trans h)

variable (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) (ψ : SourceFiniteFieldConventionR5.Convention L p) (hkp : k.Coprime p)

include F p ψ hkp in
theorem supported_degree_bounds (ha : 0 < a)
    (o : Orbits (torusAutomorphism φ d).toEquiv)
    (ho : (orbitLabel φ k lam hstable a d o).card ≠ 0) :
    0 < orbitDegree (torusAutomorphism φ d).toEquiv o ∧
      orbitDegree (torusAutomorphism φ d).toEquiv o ≤ rank k a := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep o
  have hx : x.val ∈ coset k lam := by
    by_contra hn
    simp only [orbitLabel_mk, if_neg hn] at ho
    exact ho rfl
  rw [orbitDegree_mk, torus_minimalPeriod]
  have hb := coset_period_bounds φ k lam hstable F p ψ hkp ⟨x.val, hx⟩
  exact ⟨hb.1, hb.2.trans (k_le_rank k ha)⟩

section FiniteTorus
variable [Finite (fixedTorus φ d)]
local instance torusFintype : Fintype (fixedTorus φ d) := Fintype.ofFinite _
local instance orbitFintype : Fintype (Orbits (torusAutomorphism φ d).toEquiv) := Fintype.ofFinite _

theorem orbit_weighted_sum :
    (∑ o : Orbits (torusAutomorphism φ d).toEquiv,
      orbitDegree (torusAutomorphism φ d).toEquiv o *
        (orbitLabel φ k lam hstable a d o).card) =
      ∑ x : fixedTorus φ d, (pointLabel φ k lam a d x).card := by
  classical
  calc
    _ = ∑ o : Orbits (torusAutomorphism φ d).toEquiv,
        ∑ x : {x : fixedTorus φ d // Quotient.mk _ x = o},
          (pointLabel φ k lam a d x.val).card := by
      apply Finset.sum_congr rfl
      intro o _
      rw [← orbit_fiber_card (torusAutomorphism φ d).toEquiv o]
      have he (x : {x : fixedTorus φ d // Quotient.mk _ x = o}) :
          pointLabel φ k lam a d x.val = orbitLabel φ k lam hstable a d o := by
        change orbitLabel φ k lam hstable a d (Quotient.mk _ x.val) = _
        exact congrArg (orbitLabel φ k lam hstable a d) x.property
      simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.card_eq_fintype_card, Nat.cast_id]
    _ = _ := Fintype.sum_fiberwise
      (fun x : fixedTorus φ d => (Quotient.mk _ x : Orbits (torusAutomorphism φ d).toEquiv))
      (fun x => (pointLabel φ k lam a d x).card)

end FiniteTorus

section CommonLevel
variable (ha : 0 < a) [Finite (fixedTorus φ (rank k a).factorial)]
local instance commonTorusFintype : Fintype (fixedTorus φ (rank k a).factorial) := Fintype.ofFinite _
local instance commonOrbitFintype :
    Fintype (Orbits (torusAutomorphism φ (rank k a).factorial).toEquiv) := Fintype.ofFinite _
local instance commonBoundedFinite :
    Finite (BoundedOrbits (torusAutomorphism φ (rank k a).factorial).toEquiv (rank k a)) :=
  Finite.of_injective Subtype.val Subtype.val_injective
local instance commonBoundedFintype :
    Fintype (BoundedOrbits (torusAutomorphism φ (rank k a).factorial).toEquiv (rank k a)) :=
  Fintype.ofFinite _

include hstable F p ψ hkp ha in
theorem point_weighted_sum :
    (∑ x : fixedTorus φ (rank k a).factorial,
      (pointLabel φ k lam a (rank k a).factorial x).card) = rank k a := by
  classical
  letI : Fintype (coset k lam) := Fintype.ofFinite _
  let e := toTorus φ k lam hstable F p ψ hkp (rank k a) (k_le_rank k ha)
  have hs := Fintype.sum_of_injective e
    (toTorus_injective φ k lam hstable F p ψ hkp (rank k a) (k_le_rank k ha))
    (fun _ : coset k lam => (staircase a).card)
    (fun x => (pointLabel φ k lam a (rank k a).factorial x).card)
    (by
      intro x hx
      have hm : x.val ∉ coset k lam := by
        intro hm
        exact hx ⟨⟨x.val, hm⟩, Subtype.ext rfl⟩
      simp only [pointLabel, if_neg hm]
      rfl)
    (by
      intro x
      change (staircase a).card = (if x.val ∈ coset k lam then staircase a else ⊥).card
      rw [if_pos x.property])
  rw [← hs]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card, coset_card F p ψ k hkp lam]
  rfl

include F p ψ hkp ha in
theorem bounded_weighted_sum :
    (∑ o : BoundedOrbits (torusAutomorphism φ (rank k a).factorial).toEquiv (rank k a),
      degree (torusAutomorphism φ (rank k a).factorial).toEquiv o *
        (orbitLabel φ k lam hstable a (rank k a).factorial o.val).card) = rank k a := by
  classical
  let emb : BoundedOrbits (torusAutomorphism φ (rank k a).factorial).toEquiv (rank k a) ↪
      Orbits (torusAutomorphism φ (rank k a).factorial).toEquiv :=
    ⟨Subtype.val, Subtype.val_injective⟩
  calc
    _ = ∑ o : Orbits (torusAutomorphism φ (rank k a).factorial).toEquiv,
        orbitDegree (torusAutomorphism φ (rank k a).factorial).toEquiv o *
          (orbitLabel φ k lam hstable a (rank k a).factorial o).card := by
      apply Fintype.sum_of_injective emb emb.injective
      · intro o ho
        have hz : (orbitLabel φ k lam hstable a (rank k a).factorial o).card = 0 := by
          by_contra hn
          exact ho ⟨⟨o, supported_degree_bounds φ k lam hstable a (rank k a).factorial
            F p ψ hkp ha o hn⟩, rfl⟩
        rw [hz, mul_zero]
      · intro o
        rfl
    _ = _ := (orbit_weighted_sum φ k lam hstable a (rank k a).factorial).trans
      (point_weighted_sum φ k lam hstable a F p ψ hkp ha)

def labels : SourceScalarDualOrbitsR5.ScalarLabels L φ (rank k a).factorial (rank k a) :=
  ⟨fun o => orbitLabel φ k lam hstable a (rank k a).factorial o.val,
    bounded_weighted_sum φ k lam hstable a F p ψ hkp ha⟩

theorem labels_apply (o : BoundedOrbits (torusAutomorphism φ (rank k a).factorial).toEquiv
    (rank k a)) (x : fixedTorus φ (rank k a).factorial) (hx : Quotient.mk _ x = o.val) :
    (labels φ k lam hstable a F p ψ hkp ha).val o =
      if x.val ∈ coset k lam then staircase a else ⊥ := by
  change orbitLabel φ k lam hstable a (rank k a).factorial o.val = _
  rw [← hx]
  rfl

theorem labels_ne_bot_iff (o : BoundedOrbits (torusAutomorphism φ (rank k a).factorial).toEquiv
    (rank k a)) :
    (labels φ k lam hstable a F p ψ hkp ha).val o ≠ ⊥ ↔
      (representative (torusAutomorphism φ (rank k a).factorial).toEquiv o).val ∈ coset k lam := by
  rw [labels_apply φ k lam hstable a F p ψ hkp ha o o.val.out (Quotient.out_eq o.val)]
  change (if o.val.out.val ∈ coset k lam then staircase a else ⊥) ≠ ⊥ ↔
    o.val.out.val ∈ coset k lam
  by_cases hx : o.val.out.val ∈ coset k lam
  · simp [hx, staircase_ne_bot ha]
  · simp [hx]

def supportPoint (x : coset k lam) :
    BoundedPoints (torusAutomorphism φ (rank k a).factorial).toEquiv (rank k a) := by
  refine ⟨toTorus φ k lam hstable F p ψ hkp (rank k a) (k_le_rank k ha) x, ?_⟩
  rw [torus_minimalPeriod]
  have hb := coset_period_bounds φ k lam hstable F p ψ hkp x
  exact ⟨hb.1, hb.2.trans (k_le_rank k ha)⟩

@[simp] theorem supportPoint_val (x : coset k lam) :
    (supportPoint φ k lam hstable a F p ψ hkp ha x).val.val = x.val := rfl

theorem labels_supportPoint (x : coset k lam) :
    (labels φ k lam hstable a F p ψ hkp ha).val
      (pointOrbit _ (rank k a) (supportPoint φ k lam hstable a F p ψ hkp ha x)) =
        staircase a := by
  change (if x.val ∈ coset k lam then staircase a else ⊥) = _
  exact if_pos x.property

end CommonLevel
end Feit.OrdinaryUniformTorusLabelR6
