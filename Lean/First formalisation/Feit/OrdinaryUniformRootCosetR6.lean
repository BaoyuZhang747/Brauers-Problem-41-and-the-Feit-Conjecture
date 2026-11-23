import Feit.ActualSourceScalarLabelsR5
import Feit.ScalarCosetStabilizerR3
import Feit.StaircaseDimensionR3

/-! The literal uniform source coset in the algebraic finite-field units.
Its cardinality and Frobenius periods are proved from the actual root group
and the given source stability. In particular, inclusion in the common n!
fixed torus is a conclusion, not an input. This constructs no character or
ambient semisimple parametrization. Source: uniform_staircases.tex 11--19. -/

noncomputable section
namespace Feit.OrdinaryUniformRootCosetR6
open Function FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
open ScalarCosetStabilizerR3

variable {L : Type*} [Field L]

abbrev coset (k : ℕ) (lam : Lˣ) : Set Lˣ := ScalarCosetStabilizerR3.support (rootsOfUnity k L) lam

def rootsCosetEquiv (k : ℕ) (lam : Lˣ) : rootsOfUnity k L ≃ coset k lam where
  toFun z := ⟨lam * z.val, by
    change lam⁻¹ * (lam * z.val) ∈ rootsOfUnity k L
    simpa only [inv_mul_cancel_left] using z.property⟩
  invFun x := ⟨lam⁻¹ * x.val, x.property⟩
  left_inv z := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp

instance coset_finite (k : ℕ) [NeZero k] (lam : Lˣ) : Finite (coset k lam) :=
  Finite.of_equiv (rootsOfUnity k L) (rootsCosetEquiv k lam)

section Cardinality
variable (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)

include F p ψ hkp in
theorem coset_card : Nat.card (coset k lam) = k := by
  calc
    _ = Nat.card (rootsOfUnity k L) := (Nat.card_congr (rootsCosetEquiv k lam)).symm
    _ = Nat.card (rootsOfUnity k ℂ) := Nat.card_congr
      (SourceFiniteFieldConventionR5.rootsEquiv F L p ψ k (NeZero.pos k) hkp)
    _ = k := Complex.card_rootsOfUnity k

end Cardinality

variable (φ : MulAut Lˣ) (k : ℕ) [NeZero k] (lam : Lˣ)

/-- The manuscript's literal forward stability of the scalar coset. -/
abbrev Stable : Prop := ∀ x ∈ coset k lam, φ x ∈ coset k lam

theorem stable_iff : Stable φ k lam ↔ lam⁻¹ * φ lam ∈ rootsOfUnity k L := by
  constructor
  · intro h
    exact h lam (self_mem_support _ _)
  · intro h x hx
    have hm : φ (lam⁻¹ * x) ∈ rootsOfUnity k L := by
      change lam⁻¹ * x ∈ rootsOfUnity k L at hx
      rw [mem_rootsOfUnity] at hx ⊢
      rw [← map_pow, hx, map_one]
    have hh := (rootsOfUnity k L).mul_mem h hm
    simpa [map_mul, map_inv, mul_assoc] using hh

variable (hstable : Stable φ k lam)

def supportMap : coset k lam → coset k lam :=
  fun x => ⟨φ x.val, hstable x.val x.property⟩

theorem supportMap_injective : Injective (supportMap φ k lam hstable) := by
  intro x y h
  exact Subtype.ext (φ.injective (congrArg Subtype.val h))

include hstable in
theorem mem_coset_frobenius_iff (x : Lˣ) : φ x ∈ coset k lam ↔ x ∈ coset k lam := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Finite.surjective_of_injective
      (supportMap_injective φ k lam hstable) (⟨φ x, hx⟩ : coset k lam)
    have he : y.val = x := φ.injective (congrArg Subtype.val hy)
    exact he ▸ y.property
  · exact hstable x

theorem supportMap_iterate_val (r : ℕ) (x : coset k lam) :
    ((supportMap φ k lam hstable)^[r] x).val = φ^[r] x.val := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]
    rfl

theorem supportMap_periodic_iff (r : ℕ) (x : coset k lam) :
    IsPeriodicPt (supportMap φ k lam hstable) r x ↔ IsPeriodicPt φ r x.val := by
  constructor
  · intro h
    exact (supportMap_iterate_val φ k lam hstable r x).symm.trans
      (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext ((supportMap_iterate_val φ k lam hstable r x).trans h)

theorem supportMap_minimalPeriod (x : coset k lam) :
    minimalPeriod (supportMap φ k lam hstable) x = minimalPeriod φ x.val :=
  minimalPeriod_eq_minimalPeriod_iff.mpr (fun r => supportMap_periodic_iff φ k lam hstable r x)

variable (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) (ψ : SourceFiniteFieldConventionR5.Convention L p) (hkp : k.Coprime p)

include hstable F p ψ hkp in
theorem coset_period_bounds (x : coset k lam) :
    0 < minimalPeriod φ x.val ∧ minimalPeriod φ x.val ≤ k := by
  letI : Fintype (coset k lam) := Fintype.ofFinite _
  rw [← supportMap_minimalPeriod φ k lam hstable]
  refine ⟨minimalPeriod_pos_of_mem_periodicPts
    ((supportMap_injective φ k lam hstable).mem_periodicPts x), ?_⟩
  calc
    _ ≤ Fintype.card (coset k lam) := minimalPeriod_le_card
    _ = k := by rw [← Nat.card_eq_fintype_card, coset_card F p ψ k hkp lam]

include hstable F p ψ hkp in
theorem coset_mem_fixedTorus (n : ℕ) (hkn : k ≤ n) (x : coset k lam) :
    x.val ∈ fixedTorus φ n.factorial := by
  apply isPeriodicPt_iff_minimalPeriod_dvd.mpr
  have hx := coset_period_bounds φ k lam hstable F p ψ hkp x
  exact Nat.dvd_factorial hx.1 (hx.2.trans hkn)

def toTorus (n : ℕ) (hkn : k ≤ n) (x : coset k lam) : fixedTorus φ n.factorial :=
  ⟨x.val, coset_mem_fixedTorus φ k lam hstable F p ψ hkp n hkn x⟩

@[simp] theorem toTorus_val (n : ℕ) (hkn : k ≤ n) (x : coset k lam) :
    (toTorus φ k lam hstable F p ψ hkp n hkn x).val = x.val := rfl

theorem toTorus_injective (n : ℕ) (hkn : k ≤ n) :
    Injective (toTorus φ k lam hstable F p ψ hkp n hkn) := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : fixedTorus φ n.factorial => z.val) h)

end Feit.OrdinaryUniformRootCosetR6
