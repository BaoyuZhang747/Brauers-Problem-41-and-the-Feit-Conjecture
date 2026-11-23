import Feit.CarterGammaLongestReflectionEnumerationR24
import Feit.CarterNormalizedOperatorBraidR18
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Ring.Parity

/-! The parameters of the SAME original normalized family extend to a
conjugacy-invariant function on its actual relative reflection subgroup.
Odd-braid parameter equality is derived from the original supported operators.
No integer q-exponent, generic deformation family or specialization label is
asserted. Only the attributed Inversion alias occurs in this import closure. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaReflectionParameterR25

theorem parameter_eq_of_isConj {B W A : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (q : B → A)
    (hodd : ∀ i j, ¬Even (M i j) → q i = q j) (i j : B)
    (hij : IsConj (cs.simple i) (cs.simple j)) : q i = q j := by
  by_contra h
  have hji : q j ≠ q i := Ne.symm h
  let f : B → ℤ := fun k => if q k = q i then -1 else 1
  have hf : M.IsLiftable f := by
    intro k l
    by_cases he : Even (M k l)
    · by_cases hk : q k = q i <;> by_cases hl : q l = q i <;>
        simp [f, hk, hl, he.neg_one_pow]
    · have hkl := hodd k l he
      have hfl : f k = f l :=
        congrArg (fun x => if x = q i then (-1 : ℤ) else 1) hkl
      rw [hfl]
      by_cases hl : q l = q i <;> simp [f, hl]
  have hs := isConj_iff_eq.mp ((cs.lift ⟨f, hf⟩).map_isConj hij)
  have hn : (-1 : ℤ) = 1 := by
    simpa [f, hji] using hs
  exact (by decide : (-1 : ℤ) ≠ 1) hn

theorem exists_class_parameter {B W A : Type*} [Group W] [Zero A]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (q : B → A)
    (hodd : ∀ i j, ¬Even (M i j) → q i = q j) :
    ∃ f : W → A,
      (∀ i, f (cs.simple i) = q i) ∧
      (∀ w t, f (w * t * w⁻¹) = f t) ∧
      (∀ t, ¬cs.IsReflection t → f t = 0) ∧
      (∀ t, cs.IsReflection t → ∃ i, f t = q i) := by
  let f : W → A := fun t =>
    if h : ∃ i, IsConj (cs.simple i) t then q h.choose else 0
  have hval : ∀ (t : W) (i : B), IsConj (cs.simple i) t → f t = q i := by
    intro t i hi
    have ht : ∃ j, IsConj (cs.simple j) t := ⟨i, hi⟩
    dsimp only [f]
    rw [dif_pos ht]
    exact parameter_eq_of_isConj cs q hodd ht.choose i (ht.choose_spec.trans hi.symm)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro i
    exact hval _ i (IsConj.refl _)
  · intro w t
    have hc : IsConj t (w * t * w⁻¹) := isConj_iff.mpr ⟨w, rfl⟩
    by_cases ht : ∃ i, IsConj (cs.simple i) t
    · obtain ⟨i, hi⟩ := ht
      rw [hval _ i (hi.trans hc), hval _ i hi]
    · have hwt : ¬∃ i, IsConj (cs.simple i) (w * t * w⁻¹) := by
        rintro ⟨i, hi⟩
        exact ht ⟨i, hi.trans hc.symm⟩
      simp only [f, dif_neg ht, dif_neg hwt]
  · intro t ht
    have hn : ¬∃ i, IsConj (cs.simple i) t := by
      rintro ⟨i, hi⟩
      obtain ⟨w, hw⟩ := isConj_iff.mp hi
      exact ht ⟨w, i, hw.symm⟩
    exact dif_neg hn
  · intro t ht
    obtain ⟨w, i, hi⟩ := ht
    exact ⟨i, hval t i (isConj_iff.mpr ⟨w, hi.symm⟩)⟩

open Representation CoinducedSupportEvaluationR16 CarterCoefficientSupportSpaceR16
open CoinducedSupportBasisR17 CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14 CarterGammaCanonicalReflectionR17 CarterOffGammaRawReverseR15
open PositiveExtremeRayR17 ParabolicLeviProjectionR13 CarterGammaWordMinimumR17
open InvolutionWordLengthR17 FinitePositiveConeGeneratorsR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem original_class_parameter {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C)
    (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
    (hproduct : ReducedWordProduct C) (hcomm : OrderedCommutators C)
    (hstruct : StructuralDomain C p)
    (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
    (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) [IsIrreducible rho]
    (hcusp : Cuspidal C J rho) (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ))
    (T : Finset (X ⧸ C.rootSpan J))
    (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
    (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)))
    (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
    (hgen : ∀ q ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T q) :
    let geo := standardGeometry C hgeo
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (geo.full J hJ).normal
    let Z := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (geo.full J hJ).disjoint (geo.full J hJ).product rho
    let s := simple C hBN hroot hgeo longest J rho T hT
    let cs := CarterGammaCoxeterSystemR18.system
      C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen
    ∀ A : T → End (C.parabolic b J) Z,
      (∀ i, A i ∈ supportSpace (C.parabolic b J) Z (C.representative (s i))) →
      (∀ i, A i ≠ 0) → ∀ param : T → ℚ,
      (∀ i, 1 < param i) →
      (∀ i, (A i).toLinearMap * (A i).toLinearMap =
        ((param i : ℂ) - 1) • (A i).toLinearMap + (param i : ℂ) • 1) →
      (∀ i, LinearIndependent ℂ ![(A i).toLinearMap, 1]) →
      ∃ f : generated s → ℚ,
        (∀ i, f (CarterGammaCoxeterPresentationR17.generator C hBN hroot hgeo longest J rho T hT i) = param i) ∧
        (∀ w t, f (w * t * w⁻¹) = f t) ∧
        (∀ t, ¬cs.IsReflection t → f t = 0) ∧
        (∀ t, cs.IsReflection t → ∃ i, f t = param i) ∧
        (∀ t, cs.IsReflection t → 1 < f t) := by
  intro geo
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (geo.full J hJ).normal
  intro Z s cs A hA hnA param hp hquad hind
  have hodd : ∀ i j, ¬Even ((CarterGammaCoxeterPresentationR17.matrix
      C hBN hroot hgeo longest J rho T hT hlin) i j) → param i = param j := by
    intro i j hij
    exact (CarterNormalizedOperatorBraidR18.alternating_eq
      C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm
      hstruct hG1 hG2 J hJ rho hcusp z hz T hT hext hgen
      A hA hnA param hp hquad hind i j).2 hij
  obtain ⟨f, hs, hc, hz, hv⟩ := exists_class_parameter cs param hodd
  refine ⟨f, ?_, hc, hz, hv, ?_⟩
  · intro i
    have hi := hs i
    simpa only [cs, CarterGammaCoxeterSystemR18.system_simple] using hi
  · intro t ht
    obtain ⟨i, hi⟩ := hv t ht
    rw [hi]
    exact hp i

end Feit.CarterGammaReflectionParameterR25
