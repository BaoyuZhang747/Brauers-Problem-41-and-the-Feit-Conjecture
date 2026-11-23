import Feit.E7A1D6LatticeR39
import Feit.CarterGammaCanonicalReflectionR17

/-! A bounded consequence of the SAME original D4 quotient dictionary.
The actual paired-root coordinates, quotient equivalence, and block action
of the same pair stabilizer remain structural inputs. A Gamma root cannot
have odd alpha1 coefficient. No source inhabitant, selected simple family,
normalizer classification or parameter exponent is supplied or inferred. -/
noncomputable section
set_option Elab.async false
open scoped Classical
namespace Feit.E7A1D6OriginalRelativeExclusionR57

abbrev QuotientCoordinates := ℚ × (ℚ × ℚ)

/-- The nonempty D4 quotient in the original E7 simple-root coordinates.
The positive independent A1 vector is theta, whereas alpha0=-theta. -/
def rootCoordinates (z : E7OrderSixLattice.Lattice) : QuotientCoordinates :=
  ((z 0 : ℚ) / 2,
    ((z 6 : ℚ) - (z 0 : ℚ) / 2,
      (z 5 : ℚ) - (z 6 : ℚ) - (z 0 : ℚ) / 2))

/-- Preservation of the actual A1 line and complementary D6 plane. -/
def PreservesBlocks (f : QuotientCoordinates →ₗ[ℚ] QuotientCoordinates) : Prop :=
  (∀ a : ℚ, (f (a, 0)).2 = 0) ∧
  (∀ b : ℚ × ℚ, (f (0, b)).1 = 0)

private def transportAction {V : Type*} [AddCommGroup V] [Module ℚ V]
    (e : V ≃ₗ[ℚ] QuotientCoordinates) (f : V ≃ₗ[ℚ] V) :
    QuotientCoordinates →ₗ[ℚ] QuotientCoordinates :=
  e.toLinearMap.comp (f.toLinearMap.comp e.symm.toLinearMap)

/-- A block-preserving reflection with line displacement has its reflecting
vector entirely in one block. The displacement premise is on ALL vectors. -/
theorem reflection_vector_in_one_block
    (f : QuotientCoordinates →ₗ[ℚ] QuotientCoordinates)
    (q : QuotientCoordinates) (hb : PreservesBlocks f)
    (hn : f q = -q)
    (hl : ∀ x, f x - x ∈ Submodule.span ℚ {q}) :
    q.1 = 0 ∨ q.2 = 0 := by
  by_cases hq1 : q.1 = 0
  · exact Or.inl hq1
  right
  by_contra hq2
  let a : QuotientCoordinates := (q.1, 0)
  let b : QuotientCoordinates := (0, q.2)
  have hab : a + b = q := by ext <;> simp [a, b]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hl a)
  have hc2 : c • q.2 = 0 := by
    have h := congrArg (fun x : QuotientCoordinates => x.2) hc
    simpa [a, hb.1 q.1] using h
  have hc0 : c = 0 := (smul_eq_zero.mp hc2).resolve_right hq2
  have hfa : f a = a := by
    rw [hc0, zero_smul] at hc
    exact sub_eq_zero.mp hc.symm
  have hfirst : q.1 = -q.1 := by
    calc
      q.1 = (f a).1 := by rw [hfa]
      _ = (f (a + b)).1 := by rw [map_add]; simp [b, hb.2 q.2]
      _ = -q.1 := by rw [hab, hn]; rfl
  exact hq1 (by linarith)

/-- Either block condition forces even original alpha1 coefficient.
This is an integer-coordinate deduction, not a root-evaluation theorem. -/
theorem first_coefficient_even_of_one_block (z : E7OrderSixLattice.Lattice)
    (h : (rootCoordinates z).1 = 0 ∨ (rootCoordinates z).2 = 0) :
    (2 : ℤ) ∣ z 0 := by
  rcases h with h | h
  · have hq : (z 0 : ℚ) = 0 := by
      change (z 0 : ℚ) / 2 = 0 at h
      linarith
    have hz : z 0 = 0 := by exact_mod_cast hq
    rw [hz]
    exact dvd_zero 2
  · have hu := congrArg (fun x : ℚ × ℚ => x.1) h
    change (z 6 : ℚ) - (z 0 : ℚ) / 2 = 0 at hu
    have hq : (z 0 : ℚ) = 2 * (z 6 : ℚ) := by linarith
    have hz : z 0 = 2 * z 6 := by exact_mod_cast hq
    exact ⟨z 6, hz⟩

open CarterSplitRootCarrierR14 CarterRelativeActionR14
  CarterOriginalBaseFactProposalsR14 CarterGammaCanonicalReflectionR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G}

/-- Apply the actual Gamma reflection on the SAME quotient and pair.
The normalizer dictionary must give block preservation for every actual
pair-stabilizing Weyl element, not merely a desired selected generator. -/
theorem gamma_first_coefficient_even
    (C : RootCoordinates P b D) {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C) (J : Finset I) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (z : I → E7OrderSixLattice.Lattice)
    (e : (X ⧸ C.rootSpan J) ≃ₗ[ℚ] QuotientCoordinates)
    (he : ∀ a, e (relativeRoot C J a) = rootCoordinates (z a))
    (hb : ∀ (w : D.W) (hw : pairStabilizes C J rho w),
      PreservesBlocks (transportAction e (relativeEquiv C J w hw.1)))
    (a : I) (ha : a ∈ Gamma C hgeo longest J rho) :
    (2 : ℤ) ∣ z a 0 := by
  let q := relativeRoot C J a
  have hq : q ∈ relativeGamma C hgeo longest J rho := ⟨a, ha, rfl⟩
  let w := chosenWeyl C hBN hroot hgeo longest J rho q hq
  have hw : pairStabilizes C J rho w :=
    chosen_pair C hBN hroot hgeo longest J rho q hq
  let A := action C hBN hroot hgeo longest J rho q hq
  have hblocks : PreservesBlocks (transportAction e A) := hb w hw
  have hneg : transportAction e A (e q) = -(e q) := by
    change e (A (e.symm (e q))) = -(e q)
    rw [e.symm_apply_apply]
    change e (action C hBN hroot hgeo longest J rho q hq q) = -(e q)
    rw [action_neg, map_neg]
  have hline : ∀ x, transportAction e A x - x ∈ Submodule.span ℚ {e q} := by
    intro x
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (action_line C hBN hroot hgeo longest J rho q hq (e.symm x))
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c, ?_⟩
    have h := congrArg e hc
    change c • e q = e (A (e.symm x)) - x
    simpa only [map_smul, map_sub, e.apply_symm_apply] using h
  have h := reflection_vector_in_one_block (transportAction e A) (e q)
    hblocks hneg hline
  have heq : e q = rootCoordinates (z a) := he a
  rw [heq] at h
  exact first_coefficient_even_of_one_block (z a) h

end Feit.E7A1D6OriginalRelativeExclusionR57
