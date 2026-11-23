import Feit.TrialityOriginalSubsystemNegativeR55
import Feit.TrialityUnipotentRawContextR54

/-! Original unipotent conclusions with the finite subsystem constructed.
The prescribed chi and original six-plus-two labels are fixed by Context.
Both cusp signs and the principal series use the SAME finite SL3 map.
The actual algebraic subsystem and raw cohomology/HC interpretation remain
explicit; no all-character model inhabitant is asserted. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityUnipotentSubsystemMatchedR55
open scoped MatrixGroups
open CyclicAutomorphismAmbient
open TrialityOriginalSubsystemFiniteMapR55 TrialityOriginalSubsystemPrimeFieldR55
open TrialityOriginalSubsystemNegativeR55 TrialityUnipotentRawContextR54
open TrialityPositiveOriginalRawR44 TrialityNegativeOriginalRawR44

variable (F0 k : Type*) [Field F0] [Fintype F0] [Field k] [Fintype k] [Algebra F0 k]
  {p : ℕ} (hcard : Nat.card F0 = p)
  (sigma : AlgebraicClosure k →+* AlgebraicClosure k)
  (hscalarPower : ∀ a, sigma a = a ^ p)
  {G : Type*} [Group G]
  (x : Fin 6 → AlgebraicClosure k → G)
  (e : SL(3, AlgebraicClosure k) ≃* subsystem k x)
  {I : Type*} (gen : I → SL(3, AlgebraicClosure k))
  (hgen : Subgroup.closure (Set.range gen) = ⊤)
  (tau : MulAut G) (hthree : tau ^ 3 = 1)
  (hsign : ∀ i t, tau (x i t) = x i t ∨ tau (x i t) = (x i t)⁻¹)
  (F Fq : G →* G) (hF : ∀ g, F g = tau (Fq g))
  (hqparam : ∀ i, Fq (algebraicHom k x e (gen i)) =
    algebraicHom k x e (E7CoordinateLattice.specialLinearClosureFrobenius k (Fin 3) (gen i)))
  (Fp : G →* G)
  (hpparam : ∀ i, Fp (algebraicHom k x e (gen i)) =
    algebraicHom k x e (Matrix.SpecialLinearGroup.map sigma (gen i)))
  [Fintype (SkewFixedPoints.fixedSubgroup F)]
  {W Q KIdx : Type*} (f : ℕ)
  (P L U : Subgroup (SkewFixedPoints.fixedSubgroup F)) [(U.subgroupOf P).Normal]
  (C : IntermediateField ℚ ℂ) [FiniteDimensional ℚ C]
  (chi : Irr (SkewFixedPoints.fixedSubgroup F))
  (D : Context (W := W) (Q := Q) (K := KIdx) F Fp tau.toMonoidHom f P L U C chi)

include hcard hscalarPower hgen hthree hsign hF hqparam hpparam in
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
  let pos := original_positive_odd_raw F0 k hcard sigma hscalarPower x e gen hgen
    tau hthree hsign F Fq hF hqparam Fp D.hcomm D.hbij hpparam
    f C D.hC D.hI (D.labels (Sum.inr 0)).val positive hodd
  let neg := original_negative_odd_raw F0 k hcard sigma hscalarPower x e gen hgen
    tau hthree hsign F Fq hF hqparam Fp D.hcomm D.hbij hpparam
    f C D.hC D.hI (D.labels (Sum.inr 1)).val negative L0 e0 hf hsize hodd
  exact odd_matched F Fp tau.toMonoidHom f P L U C chi D p F0 k L0 pos neg

include hcard hscalarPower hgen hthree hsign hF hqparam hpparam in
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
  have hscalarTwo : ∀ a, sigma a = a ^ 2 := by
    intro a
    simpa only [hp] using hscalarPower a
  let pos := original_positive_even_raw F0 k (hcard.trans hp) sigma hscalarTwo x e gen hgen
    tau hthree hsign F Fq hF hqparam Fp D.hcomm D.hbij hpparam
    f C D.hC D.hI (D.labels (Sum.inr 0)).val positive rfl
  let neg := original_negative_even_raw F0 k (hcard.trans hp) sigma hscalarTwo x e gen hgen
    tau hthree hsign F Fq hF hqparam Fp D.hcomm D.hbij hpparam
    f C D.hC D.hI (D.labels (Sum.inr 1)).val negative rfl hdegree
  exact even_matched F Fp tau.toMonoidHom f P L U C chi D F0 k pos neg

end Feit.TrialityUnipotentSubsystemMatchedR55
