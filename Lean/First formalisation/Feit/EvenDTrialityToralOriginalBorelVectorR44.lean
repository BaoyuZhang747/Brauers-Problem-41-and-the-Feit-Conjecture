import Feit.EvenDTrialityToralOriginalLiftsR44
import Mathlib.Tactic.NoncommRing

/-! Join the original toral O13 lift relations to O15 using the SAME dual
parameter, root operator and character-coordinate dictionary. The root
matrix cube and the fixed-parameter premise of the finite certificate are
derived from the original gamma, not supplied independently.

The output is the regular invariant integral root-coordinate vector.
Its interpretation in the actual adjoint COCHARACTER lattice (with the
dual-inverse convention and a positive integral multiple when required)
and standard cocharacter-to-Borel functoriality remain explicit geometric
source applications. No raw or quotient variety is identified here. -/

set_option Elab.async false
namespace Feit.EvenDTrialityToralOriginalBorelVectorR44
open EvenDOuterTrialityRootCertificateR44 EvenDTrialityToralLatticeBindingR44
open scoped BigOperators

private theorem matrix_cube_from_original
    {E : Type*} [Group E] (rho : E →* QMat) (gamma : E) (A : Mat)
    (hcoordinate : castMatrix A = 2 • rho gamma) (hcube : gamma^3=1) :
    A*A*A = 8 • (1 : Mat) := by
  have hp : (rho gamma)^3=1 := by rw [← map_pow, hcube, map_one]
  have hq : (castMatrix A)^3=8 • (1 : QMat) := by
    rw [hcoordinate]
    simp only [nsmul_eq_mul]
    calc
      (2 * rho gamma)^3 = 8 * (rho gamma)^3 := by noncomm_ring
      _ = 8 * 1 := by rw [hp]
  have hinj : Function.Injective castMatrix :=
    Matrix.map_injective (Int.cast_injective (α := ℚ))
  apply hinj
  simp only [map_mul, map_nsmul, map_one]
  calc
    castMatrix A * castMatrix A * castMatrix A = (castMatrix A)^3 := by noncomm_ring
    _ = _ := hq

/-- The regular invariant vector is now selected from the original toral
parameter and original correcting operators, not from an unrelated matrix
of order three or a separately asserted parameter-fixedness premise. -/
theorem original_parameter_regular_vector
    {L E Q K : Type} [AddCommGroup L] [Group E] [Group Q] [Field K]
    [MulAction E (Multiplicative L →* Kˣ)]
    (pi : E →* Q) (t : Multiplicative L →* Kˣ)
    (F : (Multiplicative L →* Kˣ) → (Multiplicative L →* Kˣ))
    (hF : Function.Injective F)
    (hcov : ∀ (g : E) (x : Multiplicative L →* Kˣ), F (g • x)=g • F x)
    (hregular : ∀ g, pi g=1 → g • t=t → g=1)
    (gamma v w : E) (r : ℕ)
    (hgamma : gamma • t=t) (hgraph : (pi gamma)^3=1)
    (hvW : pi v=1) (hwW : pi w=1)
    (hv : v • F t=t) (hw : w • F^[r] t=t)
    (p : Fin 4 → Fin 4) (s : Fin 4 → Bool) (reverse : Bool)
    (hp : Function.Bijective p)
    (hs : (∏ j, EvenDTrialityA2CocharactersR43.sign (s j))=1)
    (rho : E →* QMat)
    (hcoordinate : castMatrix (outerNumerator p s reverse)=2 • rho gamma)
    (a : L →+ L) (e : L →+ QVec) (he : Function.Injective e)
    (hact : ∀ l, (castMatrix (outerNumerator p s reverse)).mulVec (e l)=2 • e (a l))
    (hdual : ∀ l, (gamma • t) (Multiplicative.ofAdd l)=t (Multiplicative.ofAdd (a l)))
    (weights : Fin 4 → L)
    (hroot : ∀ i j : Fin 4, i<j → t (Multiplicative.ofAdd (weights i-weights j))≠1) :
    gamma^3=1 ∧ gamma*v=v*gamma ∧ v^r=w ∧
    ∃ k : Fin 4,
      (outerNumerator p s reverse).mulVec
          (regularWitness (outerNumerator p s reverse) k)=
        2 • regularWitness (outerNumerator p s reverse) k ∧
      ∀ i j : Fin 4, i<j → ∀ u v : Bool,
        EvenDTrialityA2CocharactersR43.pairing
          (EvenDTrialityA2CocharactersR43.root i j u v)
          (regularWitness (outerNumerator p s reverse) k)≠0 := by
  obtain ⟨hc,hcomm,hpower⟩ := EvenDTrialityToralOriginalLiftsR44.original_relations
    pi t F hF hcov hregular gamma v w r hgamma hgraph hvW hwW hv hw
  refine ⟨hc,hcomm,hpower,?_⟩
  apply exists_regular_fixed_for_toral_parameter p s reverse hp hs
    (matrix_cube_from_original rho gamma _ hcoordinate hc) a e he hact t weights
  · intro l
    rw [← hdual, hgamma]
  · exact hroot

end Feit.EvenDTrialityToralOriginalBorelVectorR44
