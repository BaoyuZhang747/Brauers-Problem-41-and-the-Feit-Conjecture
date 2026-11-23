import Feit.StandardUnitaryCenterEquivalenceR6
import Feit.StandardUnitaryGraphNonInnerR7
import Mathlib.FieldTheory.Finite.GaloisField

/-!
The actual rank-three unitary group in conductor-width Lemma 3.1.
The underlying field is the concrete splitting field with q squared elements.
Centrelessness and the outer involution follow from matrix calculations
already proved for the standard determinant-one unitary group.
No simplicity, perfection or character-existence hypothesis occurs here.
-/

noncomputable section
namespace Feit.ConductorWidthUnitary

open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open StandardSpecialUnitaryAutomorphismsR3

/-- The two parameter cases in conductor-width Lemma 3.1. -/
def Admissible (q : ℕ) : Prop := q = 3 ∨ q % 12 = 7

theorem admissible_ge_three {q : ℕ} (hq : Admissible q) : 3 ≤ q := by
  rcases hq with rfl | hq
  · decide
  · omega

theorem admissible_odd {q : ℕ} (hq : Admissible q) : Odd q := by
  rw [Nat.odd_iff]
  rcases hq with rfl | hq
  · decide
  · omega

theorem admissible_coprime_three {q : ℕ} (hq : Admissible q) :
    Nat.Coprime 3 (q + 1) := by
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  rw [Nat.dvd_iff_mod_eq_zero]
  rcases hq with rfl | hq
  · decide
  · omega

variable (q : ℕ) [Fact q.Prime]

/-- The quadratic field and its specified degree over the prime field. -/
abbrev QuadraticField := GaloisField q 2

theorem quadratic_degree : Module.finrank (ZMod q) (QuadraticField q) = 2 :=
  GaloisField.finrank q (by decide)

/-- Identity Gram matrix on three coordinates over the quadratic field. -/
abbrev SU3 := standardSU (ZMod q) (QuadraticField q) (quadratic_degree q) 3

theorem two_ne_zero (hq : Admissible q) : (2 : QuadraticField q) ≠ 0 := by
  intro h
  have hdiv : q ∣ 2 := (CharP.cast_eq_zero_iff (QuadraticField q) q 2).mp h
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  have := admissible_ge_three hq
  omega

theorem center_card_one (hq : Admissible q) :
    Nat.card (Subgroup.center (SU3 q)) = 1 := by
  rw [StandardUnitaryCenterEquivalenceR6.center_card (ZMod q) (QuadraticField q)
    (quadratic_degree q) 3 (by decide) (two_ne_zero q hq)]
  simpa only [Nat.card_eq_fintype_card, ZMod.card] using
    (admissible_coprime_three hq).gcd_eq_one

theorem center_eq_bot (hq : Admissible q) :
    Subgroup.center (SU3 q) = ⊥ :=
  Subgroup.eq_bot_of_card_eq _ (center_card_one q hq)

/-- Coefficient q-power on this unitary group equals inverse transpose. -/
abbrev graphInvolution : MulAut (SU3 q) :=
  graph (ZMod q) (QuadraticField q) (quadratic_degree q) 3

theorem graph_square : (graphInvolution q) ^ 2 = 1 := by
  apply DFunLike.ext
  intro g
  apply Subtype.ext
  apply Units.ext
  ext i j
  change QuadraticFiniteFieldTraceOneR2.sigma (ZMod q) (QuadraticField q) (quadratic_degree q)
      (QuadraticFiniteFieldTraceOneR2.sigma (ZMod q) (QuadraticField q) (quadratic_degree q)
        (g.val.val i j)) = g.val.val i j
  exact QuadraticFiniteFieldTraceOneR2.sigma_involutive (ZMod q) (QuadraticField q)
    (quadratic_degree q) _

theorem graph_ne_inner (g : SU3 q) : graphInvolution q ≠ MulAut.conj g := by
  rw [← conjugation_inner (ZMod q) (QuadraticField q) (quadratic_degree q) 3 g]
  exact StandardUnitaryGraphNonInnerR7.graph_ne_conjugation (ZMod q) (QuadraticField q)
    (quadratic_degree q) 3 (by decide) _

theorem graph_ne_one : graphInvolution q ≠ 1 := by
  simpa using graph_ne_inner q 1

theorem graph_order : orderOf (graphInvolution q) = 2 :=
  orderOf_eq_prime (graph_square q) (graph_ne_one q)

/-- The chosen automorphism represents a nontrivial outer automorphism,
without using any classification of the full automorphism group. -/
theorem graph_not_inner_range :
    graphInvolution q ∉ (MulAut.conj : SU3 q →* MulAut (SU3 q)).range := by
  rintro ⟨g, hg⟩
  exact graph_ne_inner q g hg.symm

theorem nonabelian (hq : Admissible q) : ∃ a b : SU3 q, a * b ≠ b * a := by
  by_contra! hab
  have eq_one (g : SU3 q) : g = 1 := by
    have hg : g ∈ Subgroup.center (SU3 q) := Subgroup.mem_center_iff.mpr (fun h => hab h g)
    rw [center_eq_bot q hq] at hg
    exact Subgroup.mem_bot.mp hg
  apply graph_ne_one q
  apply DFunLike.ext
  intro g
  exact (eq_one (graphInvolution q g)).trans (eq_one g).symm

end Feit.ConductorWidthUnitary
