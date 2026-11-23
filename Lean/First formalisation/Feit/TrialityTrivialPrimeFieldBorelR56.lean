import Feit.TrialityTrivialLiteralBorelR56
import Feit.TrialityIteratedRootFrobeniusR55
import Mathlib.FieldTheory.Finiteness
import Feit.TrialityOriginalSubsystemNegativeR55
import Feit.TrialityCanonicalRootParameterR55

/-! Original eight triality unipotent characters, with the same prime-field
root realization and actual fixed Borel. Full support is replaced by ordinary
pinned Bruhat in the literal RawInput. The actual q-map and root formula are
derived from Fp and p^f, then the retained positive/negative finite subsystem
constructions provide the same cusp inputs and principal order-four element.
No independently chosen finite subgroup, character or extension is substituted.
Original algebraic root/Borel interpretation, labels and cusp cohomology
remain explicit. This is an application of already checked parents. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityTrivialPrimeFieldBorelR56
open scoped MatrixGroups
open TrialityIteratedRootFrobeniusR55
open SL3CanonicalTransvectionGenerationR55 TrialityCanonicalRootParameterR55
open CyclicAutomorphismAmbient
open TrialityOriginalSubsystemFiniteMapR55 TrialityOriginalSubsystemPrimeFieldR55
open TrialityOriginalSubsystemNegativeR55 TrialityTrivialLiteralBorelR56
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
  (F Fp : G →* G)
  (hproot : ∀ i t, Fp (x i t) = x i (sigma t))
  [Fintype (SkewFixedPoints.fixedSubgroup F)]
  {W Q : Type*} (f : ℕ)
  (g : AmbientGeometry F Fp)
  (C : IntermediateField ℚ ℂ) [FiniteDimensional ℚ C]
  (chi : Irr (SkewFixedPoints.fixedSubgroup F))
  (D : RawInput (W := W) (Q := Q) F Fp tau.toMonoidHom f g C chi)

include hcard hscalarPower hroot hthree hsign hproot in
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
  let Fq := qMap Fp f
  have hF : ∀ v, F v = tau (Fq v) := by
    intro v
    rw [qMap_apply]
    exact D.hF v
  have hqroot := original_q_root k x Fp sigma p hscalarPower hproot f hsize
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
  exact TrialityTrivialLiteralBorelR56.odd_matched
    F Fp tau.toMonoidHom f g C chi D p F0 k L0 pos neg

include hcard hscalarPower hroot hthree hsign hproot in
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
  have hsize : Nat.card k = p ^ f := by
    rw [Module.natCard_eq_pow_finrank (K := F0), hcard, hdegree]
  let Fq := qMap Fp f
  have hF : ∀ v, F v = tau (Fq v) := by
    intro v
    rw [qMap_apply]
    exact D.hF v
  have hqroot := original_q_root k x Fp sigma p hscalarPower hproot f hsize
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
  exact TrialityTrivialLiteralBorelR56.even_matched
    F Fp tau.toMonoidHom f g C chi D F0 k pos neg

end Feit.TrialityTrivialPrimeFieldBorelR56
