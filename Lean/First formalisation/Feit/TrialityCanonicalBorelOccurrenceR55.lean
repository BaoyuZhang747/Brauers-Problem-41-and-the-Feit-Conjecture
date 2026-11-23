import Feit.TrialityLiteralBorelOccurrenceR55
import Feit.TrialityOriginalSubsystemNegativeR55
import Feit.TrialityCanonicalRootParameterR55

/-! Original unipotent conclusions with the finite subsystem constructed.
The prescribed chi and original six-plus-two labels are fixed by the literal Borel occurrence source.
Both cusp signs and the principal series use the SAME finite SL3 map.
The six canonical transvections and their literal root-parameter formulas
construct generation and both Frobenius diagrams. The actual algebraic
root realization and raw cohomology/HC interpretation remain explicit;
no all-character model inhabitant is asserted. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityCanonicalBorelOccurrenceR55
open scoped MatrixGroups
open SL3CanonicalTransvectionGenerationR55 TrialityCanonicalRootParameterR55
open CyclicAutomorphismAmbient
open TrialityOriginalSubsystemFiniteMapR55 TrialityOriginalSubsystemPrimeFieldR55
open TrialityOriginalSubsystemNegativeR55 TrialityLiteralBorelOccurrenceR55
open TrialityOriginalBorelContextR55 (AmbientGeometry)
open TrialityPositiveOriginalRawR44 TrialityNegativeOriginalRawR44

variable (F0 k : Type*) [Field F0] [Fintype F0] [Field k] [Fintype k] [Algebra F0 k]
  {p : ℕ} (hcard : Nat.card F0 = p)
  (sigma : AlgebraicClosure k →+* AlgebraicClosure k)
  (hscalarPower : ∀ a, sigma a = a ^ p)
  {G : Type*} [Group G]
  (x : Fin 6 → AlgebraicClosure k → G)
  (e : SL(3, AlgebraicClosure k) ≃* subsystem k x)
  (rootIndex : RootIndex → Fin 6) (c : RootIndex → ℤ)
  (hroot : ∀ r t, algebraicHom k x e (generator (AlgebraicClosure k) (r,t)) =
    x (rootIndex r) ((c r : AlgebraicClosure k) * t))
  (tau : MulAut G) (hthree : tau ^ 3 = 1)
  (hsign : ∀ i t, tau (x i t) = x i t ∨ tau (x i t) = (x i t)⁻¹)
  (F Fq : G →* G) (hF : ∀ g, F g = tau (Fq g))
  (hqroot : ∀ i t, Fq (x i t) =
    x i (E7CoordinateLattice.finiteFieldClosureFrobenius k t))
  (Fp : G →* G)
  (hproot : ∀ i t, Fp (x i t) = x i (sigma t))
  [Fintype (SkewFixedPoints.fixedSubgroup F)]
  {W Q : Type*} (f : ℕ)
  (g : AmbientGeometry F Fp)
  (C : IntermediateField ℚ ℂ) [FiniteDimensional ℚ C]
  (chi : Irr (SkewFixedPoints.fixedSubgroup F))
  (D : RawInput (W := W) (Q := Q) F Fp tau.toMonoidHom f g C chi)

include hcard hscalarPower hroot hthree hsign hF hqroot hproot in
/-- All original eight unipotent labels, odd characteristic, full stabilizer. -/
theorem original_odd_matched
    (positive : PositiveRaw
      (CommutingFixedRestrictionR12.automorphism F Fp D.hcomm D.hbij)
      f C D.hC D.hI (D.labels (Sum.inr 0)).val p)
    (negative : NegativeRaw
      (CommutingFixedRestrictionR12.automorphism F Fp D.hcomm D.hbij)
      f C D.hC D.hI (D.labels (Sum.inr 1)).val p)
    (L0 : Type*) [Field L0] [Algebra F0 L0] [Algebra.IsAlgebraic F0 L0] [IsAlgClosed L0]
    (e0 : k →+* L0) (hf : 0 < f) (hsize : Nat.card k = p ^ f) (hodd : (2 : k) ≠ 0) :
    Nonempty (CyclotomicMatchedPairRealization
      (SkewFixedPoints.fixedSubgroup F) chi.realization (characterStabilizer chi)) := by
  have hq := original_q_parameter_diagram k x e rootIndex c hroot Fq hqroot
  have hp' := original_parameter_diagram k x e rootIndex c hroot Fp sigma hproot
  let pos := original_positive_odd_raw F0 k hcard sigma hscalarPower x e
    (generator (AlgebraicClosure k)) (closure_range_generator (AlgebraicClosure k))
    tau hthree hsign F Fq hF hq Fp D.hcomm D.hbij hp'
    f C D.hC D.hI (D.labels (Sum.inr 0)).val positive hodd
  let neg := original_negative_odd_raw F0 k hcard sigma hscalarPower x e
    (generator (AlgebraicClosure k)) (closure_range_generator (AlgebraicClosure k))
    tau hthree hsign F Fq hF hq Fp D.hcomm D.hbij hp'
    f C D.hC D.hI (D.labels (Sum.inr 1)).val negative L0 e0 hf hsize hodd
  exact TrialityLiteralBorelOccurrenceR55.odd_matched
    F Fp tau.toMonoidHom f g C chi D p F0 k L0 pos neg

include hcard hscalarPower hroot hthree hsign hF hqroot hproot in
/-- All original eight unipotent labels in characteristic two, same carrier. -/
theorem original_even_matched [CharP k 2] (hp : p = 2)
    (positive : PositiveRaw
      (CommutingFixedRestrictionR12.automorphism F Fp D.hcomm D.hbij)
      f C D.hC D.hI (D.labels (Sum.inr 0)).val 2)
    (negative : NegativeRaw
      (CommutingFixedRestrictionR12.automorphism F Fp D.hcomm D.hbij)
      f C D.hC D.hI (D.labels (Sum.inr 1)).val 2)
    (hdegree : Module.finrank F0 k = f) :
    Nonempty (CyclotomicMatchedPairRealization
      (SkewFixedPoints.fixedSubgroup F) chi.realization (characterStabilizer chi)) := by
  have hq := original_q_parameter_diagram k x e rootIndex c hroot Fq hqroot
  have hp' := original_parameter_diagram k x e rootIndex c hroot Fp sigma hproot
  have hscalarTwo : ∀ a, sigma a = a ^ 2 := by
    intro a
    simpa only [hp] using hscalarPower a
  let pos := original_positive_even_raw F0 k (hcard.trans hp) sigma hscalarTwo x e
    (generator (AlgebraicClosure k)) (closure_range_generator (AlgebraicClosure k))
    tau hthree hsign F Fq hF hq Fp D.hcomm D.hbij hp'
    f C D.hC D.hI (D.labels (Sum.inr 0)).val positive rfl
  let neg := original_negative_even_raw F0 k (hcard.trans hp) sigma hscalarTwo x e
    (generator (AlgebraicClosure k)) (closure_range_generator (AlgebraicClosure k))
    tau hthree hsign F Fq hF hq Fp D.hcomm D.hbij hp'
    f C D.hC D.hI (D.labels (Sum.inr 1)).val negative rfl hdegree
  exact TrialityLiteralBorelOccurrenceR55.even_matched
    F Fp tau.toMonoidHom f g C chi D F0 k pos neg

end Feit.TrialityCanonicalBorelOccurrenceR55
