import Feit.ClassicalRationalSeriesConjugacyInterfaceR7

/-! Finite linear-combination reasoning for actual toral DL columns.
A single class-function expansion and a nonzero constituent pairing force
one genuine column to contribute. SAME-datum rational conjugacy then puts
the constituent in the original toral series. No character-to-series oracle
or toral-column value comparison is supplied. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.ClassicalToralColumnSpanR8

section FinitePairing
variable {G J : Type*} [Group G] [Finite G] [Fintype J]

theorem pairing_linearCombination (c : J → ℂ) (v : J → G → ℂ) (chi : G → ℂ) :
    characterInnerProduct (fun g => ∑j,c j*v j g) chi=
      ∑j,c j*characterInnerProduct (v j) chi := by
  unfold characterInnerProduct
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro g _
  ring

theorem exists_pairing_ne_zero (c : J → ℂ) (v : J → G → ℂ) (f chi : G → ℂ)
    (hexp : ∀g,f g=∑j,c j*v j g)
    (hne : characterInnerProduct f chi≠0) :
    ∃j,characterInnerProduct (v j) chi≠0 := by
  by_contra hz
  push Not at hz
  apply hne
  rw [show f=(fun g => ∑j,c j*v j g) from funext hexp,pairing_linearCombination]
  apply Finset.sum_eq_zero
  intro j _
  rw [hz j,mul_zero]
end FinitePairing

open ClassicalBlockRationalDLInterfaceR7 ClassicalRationalSeriesConjugacyInterfaceR7
variable (F L : Type) [Field F] [Finite F] [Field L] [hclosed : IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : PublishedSource F L p psi)
  (D : BlockDatum F L) (lower : Bool)

include hclosed hp hchar in
 theorem series_of_toral_expansion {J : Type*} [Fintype J]
    (hConjugacy : RationalSeriesConjugacyInput F L p psi U)
    (s : rationalDual F L D lower) (hs : semisimple F L D s.val)
    (parameter : J → rationalDual F L D lower)
    (hparameter : ∀j,semisimple F L D (parameter j).val)
    (hconj : ∀j,∃x : rationalDual F L D lower,x*parameter j*x⁻¹=s)
    (torus : J → TorusPair F L D lower)
    (htorus : ∀j,parameter j∈dualTorusPoints F L D lower (torus j))
    (c : J → ℂ) (f : rationalGroup F L D lower → ℂ)
    (hexp : ∀g,f g=∑j,c j*(U.toralColumn D lower (torus j)
      (U.dualCharacter D lower (torus j) ⟨parameter j,htorus j⟩) g : ℂ))
    (chi : Irr (rationalGroup F L D lower))
    (hne : characterInnerProduct f (fun g => chi g)≠0) :
    chi∈series p psi U D lower s := by
  obtain ⟨j,hj⟩ := exists_pairing_ne_zero c
    (fun j g => (U.toralColumn D lower (torus j)
      (U.dualCharacter D lower (torus j) ⟨parameter j,htorus j⟩) g : ℂ))
    f (fun g => chi g) hexp hne
  have hm : chi∈series p psi U D lower (parameter j) := ⟨torus j,htorus j,hj⟩
  rw [hConjugacy D lower (parameter j) s (hparameter j) hs (hconj j)] at hm
  exact hm
end Feit.ClassicalToralColumnSpanR8
