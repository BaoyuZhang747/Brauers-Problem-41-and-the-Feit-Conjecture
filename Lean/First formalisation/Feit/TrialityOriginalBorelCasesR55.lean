import Feit.TrialityOriginalPrimeFieldBorelR55
import Feit.TrialityOriginalCoverSourceConditionR55

/-! Integrate the literal fixed-Borel/prime-field construction into the original
triality dispatcher. These raw cases retain the original character throughout.
They avoid the obsolete ordered principal-multiplicity and finite-SL3-map inputs.
Actual algebraic model, labels, full support and cuspidal cohomology remain
explicit. The all-character case population and exact cover identification are
still internal applications, not supplied matched-pair conclusions. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped MatrixGroups CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalBorelCasesR55
open TrialityOriginalSubsystemFiniteMapR55 SL3CanonicalTransvectionGenerationR55
open TrialityOriginalBorelContextR55 (AmbientGeometry)
open TrialityLiteralBorelOccurrenceR55
open TrialityPositiveOriginalRawR44 TrialityNegativeOriginalRawR44
open CyclicAutomorphismAmbient

section Unipotent
variable {A : Type*} [Group A] (F : A →* A)
  [Fintype (SkewFixedPoints.fixedSubgroup F)]

/-- Original primitive inputs for either characteristic, with the same 6+2 labels. -/
inductive UnipotentCase (chi : Irr (SkewFixedPoints.fixedSubgroup F)) : Prop where
  | odd
    (F0 k0 : Type) [Field F0] [Fintype F0] [Field k0] [Fintype k0] [Algebra F0 k0]
    (p : ℕ) (hcard : Nat.card F0 = p)
    (sigma : AlgebraicClosure k0 →+* AlgebraicClosure k0)
    (hscalar : ∀ t, sigma t = t ^ p)
    (x : Fin 6 → AlgebraicClosure k0 → A)
    (e : SL(3, AlgebraicClosure k0) ≃* subsystem k0 x)
    (rootIndex : RootIndex → Fin 6) (c : RootIndex → ℤ)
    (hroot : ∀ r t, algebraicHom k0 x e (generator (AlgebraicClosure k0) (r,t)) =
      x (rootIndex r) ((c r : AlgebraicClosure k0) * t))
    (tau : MulAut A) (hthree : tau ^ 3 = 1)
    (hsign : ∀ i t, tau (x i t) = x i t ∨ tau (x i t) = (x i t)⁻¹)
    (Fp : A →* A) (hproot : ∀ i t, Fp (x i t) = x i (sigma t))
    {W Q : Type} (f : ℕ) (g : AmbientGeometry F Fp)
    (C : IntermediateField ℚ ℂ) [FiniteDimensional ℚ C]
    (D : RawInput.{_, 0, 0, 0, 0} (W := W) (Q := Q) F Fp tau.toMonoidHom f g C chi)
    (positive : PositiveRaw
      (CommutingFixedRestrictionR12.automorphism F Fp D.hcomm D.hbij)
      f C D.hC D.hI (D.labels (Sum.inr 0)).val p)
    (negative : NegativeRaw
      (CommutingFixedRestrictionR12.automorphism F Fp D.hcomm D.hbij)
      f C D.hC D.hI (D.labels (Sum.inr 1)).val p)
    (L0 : Type) [Field L0] [Algebra F0 L0] [Algebra.IsAlgebraic F0 L0] [IsAlgClosed L0]
    (e0 : k0 →+* L0) (hf : 0 < f) (hsize : Nat.card k0 = p ^ f)
    (hodd : (2 : k0) ≠ 0) : UnipotentCase chi
  | even
    (F0 k0 : Type) [Field F0] [Fintype F0] [Field k0] [Fintype k0] [Algebra F0 k0]
    (p : ℕ) (hcard : Nat.card F0 = p)
    (sigma : AlgebraicClosure k0 →+* AlgebraicClosure k0)
    (hscalar : ∀ t, sigma t = t ^ p)
    (x : Fin 6 → AlgebraicClosure k0 → A)
    (e : SL(3, AlgebraicClosure k0) ≃* subsystem k0 x)
    (rootIndex : RootIndex → Fin 6) (c : RootIndex → ℤ)
    (hroot : ∀ r t, algebraicHom k0 x e (generator (AlgebraicClosure k0) (r,t)) =
      x (rootIndex r) ((c r : AlgebraicClosure k0) * t))
    (tau : MulAut A) (hthree : tau ^ 3 = 1)
    (hsign : ∀ i t, tau (x i t) = x i t ∨ tau (x i t) = (x i t)⁻¹)
    (Fp : A →* A) (hproot : ∀ i t, Fp (x i t) = x i (sigma t))
    {W Q : Type} (f : ℕ) (g : AmbientGeometry F Fp)
    (C : IntermediateField ℚ ℂ) [FiniteDimensional ℚ C]
    (D : RawInput.{_, 0, 0, 0, 0} (W := W) (Q := Q) F Fp tau.toMonoidHom f g C chi)
    [CharP k0 2] (hp : p = 2)
    (positive : PositiveRaw
      (CommutingFixedRestrictionR12.automorphism F Fp D.hcomm D.hbij)
      f C D.hC D.hI (D.labels (Sum.inr 0)).val 2)
    (negative : NegativeRaw
      (CommutingFixedRestrictionR12.automorphism F Fp D.hcomm D.hbij)
      f C D.hC D.hI (D.labels (Sum.inr 1)).val 2)
    (hdegree : Module.finrank F0 k0 = f) : UnipotentCase chi

/-- Both raw unipotent branches construct the prescribed character's witness. -/
theorem unipotent_matched (chi : Irr (SkewFixedPoints.fixedSubgroup F))
    (D : UnipotentCase F chi) :
    Nonempty (CyclotomicMatchedPairRealization
      (SkewFixedPoints.fixedSubgroup F) chi.realization (characterStabilizer chi)) := by
  cases D with
  | odd F0 k0 p hcard sigma hscalar x e rootIndex c hroot tau hthree hsign Fp hproot
      f g C D positive negative L0 e0 hf hsize hodd =>
    exact TrialityOriginalPrimeFieldBorelR55.original_odd_matched
      F0 k0 hcard sigma hscalar x e rootIndex c hroot tau hthree hsign F Fp hproot
      f g C chi D positive negative L0 e0 hf hsize hodd
  | even F0 k0 p hcard sigma hscalar x e rootIndex c hroot tau hthree hsign Fp hproot
      f g C D hp positive negative hdegree =>
    exact TrialityOriginalPrimeFieldBorelR55.original_even_matched
      F0 k0 hcard sigma hscalar x e rootIndex c hroot tau hthree hsign F Fp hproot
      f g C chi D hp positive negative hdegree

end Unipotent
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open CyclicAutomorphismAmbient
variable (k : Type) [Field k]
  (G : Grp (Over (Spec (CommRingCat.of k)))) (F : End G)
  [Fintype (fixedPoints k F)]

/-- All retained branches, now also admitting the literal Borel raw construction.
The all-character population remains to be supplied by the original applications. -/
def RawCase (chi : Irr (fixedPoints k F)) : Prop :=
  TrialityAllOriginalCasesR55.RawCase k G F chi ∨ UnipotentCase (pointEnd k F) chi

theorem full_stabilizer (chi : Irr (fixedPoints k F)) (D : RawCase k G F chi) :
    Nonempty (CyclotomicMatchedPairRealization (fixedPoints k F)
      chi.realization (characterStabilizer chi)) := by
  rcases D with old | original
  · exact TrialityAllOriginalCasesR55.full_stabilizer k G F chi old
  · exact unipotent_matched (pointEnd k F) chi original

theorem ordinary_full (hcases : ∀ chi : Irr (fixedPoints k F), RawCase k G F chi)
    (rho : OrdinaryIrreducibleCharacter (fixedPoints k F)) :
    Nonempty (CyclotomicMatchedPairRealization (fixedPoints k F)
      rho rho.automorphismStabilizer) := by
  obtain ⟨P⟩ := full_stabilizer k G F (Irr.ofOrdinary rho) (hcases (Irr.ofOrdinary rho))
  have hs : characterStabilizer (Irr.ofOrdinary rho) =
      (Irr.ofOrdinary rho).realization.automorphismStabilizer := by
    ext a
    change (∀ m, (Irr.ofOrdinary rho) (a m) = (Irr.ofOrdinary rho) m) ↔
      (∀ m, (Irr.ofOrdinary rho).realization.character (a m) =
        (Irr.ofOrdinary rho).realization.character m)
    rw [Irr.realization_character]
  rw [hs] at P
  exact ⟨IrrSourceConditionAssemblyR54.ordinaryFullOfIrr rho P⟩

theorem source_condition {T : Type} [Group T] (e : fixedPoints k F ≃* T)
    (hcases : ∀ chi : Irr (fixedPoints k F), RawCase k G F chi) :
    CyclotomicSourceCondition T :=
  TypeASourceTransportR43.sourceCondition_of_equiv_fullStabilizer
    e (ordinary_full k G F hcases)

theorem has_source (S : NonabelianFiniteSimpleGroup.{0})
    (C : FiniteUniversalCover S) (e : fixedPoints k F ≃* C.Carrier)
    (hcases : ∀ chi : Irr (fixedPoints k F), RawCase k G F chi) : HasCyclotomicSource S :=
  ⟨C, source_condition k G F e hcases⟩

end Feit.TrialityOriginalBorelCasesR55
