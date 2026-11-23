import Feit.F4RationalCuspidalConclusionR32
import Feit.F4NativePolynomialFamilySelectionR32
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FinCases

/-! The three original rational cuspidal rows from their complete local
weight filtrations and literal raw-table trace. Root and primary parameters
are chosen internally. Selected families, signed totals and local/global
returns are deductions, not source assumptions. -/
noncomputable section
open scoped BigOperators
namespace Feit.F4RationalCuspidalRawConclusionR32
open NumberField IsDedekindDomain EndomorphismFixedPeriodR11
open CyclicAutomorphismAmbient CoxeterGalleryRegularGlobalR30
open G2PlusEvenFixedSubgroupR30 F4CoxeterCoefficientRowsR30
open F4FullWeightFamilySelectionR32 F4HeckeFourierPolynomialSumsR32
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

private theorem factors_exist (f : ℕ) (hr : 0 < 2 * f) :
    ∃ p : ℕ × ℕ, f = 2 ^ p.1 * p.2 ∧ Odd p.2 := by
  obtain ⟨a, b, hb, hf⟩ := Nat.exists_eq_two_pow_mul_odd (n := f) (by omega)
  exact ⟨(a, b), hf, hb⟩

def factors (f : ℕ) (hr : 0 < 2 * f) : ℕ × ℕ :=
  Classical.choose (factors_exist f hr)

theorem factors_spec (f : ℕ) (hr : 0 < 2 * f) :
    f = 2 ^ (factors f hr).1 * (factors f hr).2 ∧ Odd (factors f hr).2 :=
  Classical.choose_spec (factors_exist f hr)

private theorem root_exists (f : ℕ) (hr : 0 < 2 * f) (negative : Bool) :
    ∃ alpha : cyclotomicClosureˣ,
      if negative then (alpha : cyclotomicClosure) ^ (2 * f) = -1 else alpha = 1 := by
  cases negative with
  | false => exact ⟨1, rfl⟩
  | true =>
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) hr
      obtain ⟨alpha, ha⟩ := SameRootCyclotomicLineR29.exists_same_root_unit
        z (-1) (2 * f) 2 hr (by decide) hz (by norm_num)
      refine ⟨alpha, ?_⟩
      change (alpha : cyclotomicClosure) ^ (2 * f) = -1
      apply Subtype.ext
      change ((alpha : cyclotomicClosure) : ℂ) ^ (2 * f) = -1
      rw [ha]
      exact hz

def root (f : ℕ) (hr : 0 < 2 * f) (negative : Bool) : cyclotomicClosureˣ :=
  Classical.choose (root_exists f hr negative)

theorem root_spec (f : ℕ) (hr : 0 < 2 * f) (negative : Bool) :
    if negative then (root f hr negative : cyclotomicClosure) ^ (2 * f) = -1
      else root f hr negative = 1 :=
  Classical.choose_spec (root_exists f hr negative)

namespace Internal
variable {X : Type*} [Group X] {sigma : X →* X} {f : ℕ} {hr : 0 < 2 * f}
  [Finite (fixed sigma (2 * f))]
  (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
  (i8 : cyclotomicField 8 →ₐ[ℚ] K)
  (chi : Irr (fixed sigma (2 * f))) (row : Fin 3)
  (models : F4RationalCuspidalGlobalR31.Internal.Models K hK hI
    (sigma := sigma) (hr := hr) (root f hr (decide (row = 0))))

local notation "a0" => Prod.fst (factors f hr)
local notation "b0" => Prod.snd (factors f hr)
local notation "alpha" => root f hr (decide (row = 0))
local notation "phi" => automorphism sigma (2 * f) hr
local notation "E" => coefficientField K hK hI
  (sigma := sigma) (hr := hr) alpha
local notation "Base" => baseField K hK hI
  (sigma := sigma) (hr := hr) alpha
local notation "Places" => CoxeterGalleryRegularGlobalR30.Places K hK hI
  (sigma := sigma) (hr := hr) alpha

local instance completionCharZero (v : Places) : CharZero (v.adicCompletion Base) :=
  charZero_of_injective_ringHom (algebraMap Base (v.adicCompletion Base)).injective

local instance closureCharZero (v : Places) : CharZero (models v).closure :=
  charZero_of_injective_ringHom (models v).coefficientEmbedding.injective

theorem from_full_weight_families {B : Type*}
    (hphi : orderOf phi = 2 * f) (hchi : chi.field = ⊥)
    (hinv : ∀ g : fixed sigma (2 * f), chi (phi g) = chi g)
    {P : Prop}
    (finish : ∀ (negative : Bool),
      (if negative then (alpha : cyclotomicClosure) ^ (2 * f) = -1 else alpha = 1) →
      ∀ (hA : BrauerRealisationInput (Ambient phi))
        (hH : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H),
      F4RationalCuspidalGlobalR31.Internal.JoinedLocalReturns K hK hI
        (sigma := sigma) (hr := hr) alpha chi models hA → P)
    (D : F4RationalGradedPullbackR31.Geometry (B := B)
      (conjugationAction (normalInPreimage phi b0) (outerLift phi b0)) (2 ^ (a0 + 1)))
    (thetaK : ∀ (v : Places), ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      normalInPreimage phi b0 → v.adicCompletion Base)
    (M : ∀ (v : Places), ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) → ℕ)
    (hM : ∀ (v : Places) (hv : ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})), 0 < M v hv)
    (raw : ∀ (v : Places) (hv : ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})),
      FullData (normalInPreimage phi b0) (outerLift phi b0) (2 ^ (a0 + 1)) D
        (if row = 0 then -1 else 1)
        ((Units.map (F4RationalCompletedLocalReturnsR32.localEmbedding K hK hI
          i8 (sigma := sigma) (hr := hr) alpha v).toMonoidHom
          (twoUnit 8)) ^ f) (thetaK v hv))
    (htrace : ∀ (v : Places) (hv : ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}))
      (r : ℕ), 0 < r → M v hv ∣ r →
      (∑ i, (((-1 : ℤ) ^ (raw v hv).degree i * ((raw v hv).multiplicity i : ℤ) : ℤ) :
          v.adicCompletion Base) *
        (((if row = 0 then -1 else 1) *
          ((Units.map (F4RationalCompletedLocalReturnsR32.localEmbedding K hK hI
            i8 (sigma := sigma) (hr := hr) alpha v).toMonoidHom
            (twoUnit 8)) ^ f) ^ (raw v hv).weight i : (v.adicCompletion Base)ˣ) :
          v.adicCompletion Base) ^ r) =
      (if row = 0 then (-1 : v.adicCompletion Base) else 1) ^ r *
        algebraMap ℚ (v.adicCompletion Base)
          ((∑ i : Fin 25, Polynomial.C (fourier i row) *
            (if row = 0 then w8Values i else w4Values i)).eval (((2 ^ f : ℕ) : ℚ) ^ r)))
    (hA : BrauerRealisationInput (Ambient phi))
    (hH : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H)
    (hN2 : BrauerRealisationInput (normalInPreimage phi b0))
    (hQ2 : BrauerRealisationInput (preimage phi b0 ⧸ normalInPreimage phi b0))
    (htheta : ∀ (v : Places) (hv : ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}))
      (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      (∀ x : E, j (IntermediateField.inclusion
        (finiteAmbient K hK hI
          (sigma := sigma) (hr := hr) alpha).toAmbient.field_le_closure x) =
          (models v).coefficientEmbedding x) →
      ∀ n : normalInPreimage phi b0,
        algebraMap (v.adicCompletion Base) (models v).closure (thetaK v hv n) =
          j ((CharacterExtensions.normalCharacter (normal phi) (normalCharacter phi chi)
            (preimage phi b0) (CharacterExtensions.le_quotientPreimage
              (normal phi) (outerSubgroup phi b0))).closureValue n))
    (hcompare : ∀ (v : Places) (hv : ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}))
      (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      (∀ x : E, j (IntermediateField.inclusion
        (finiteAmbient K hK hI
          (sigma := sigma) (hr := hr) alpha).toAmbient.field_le_closure x) =
          (models v).coefficientEmbedding x) →
      CyclotomicVirtualTraceComparisonInputR29.Input (preimage phi b0) (models v).closure j)
    : P := by
  classical
  have hfpos : 0 < f := by omega
  obtain ⟨hf, hb⟩ := factors_spec f hr
  have halpha := root_spec f hr (decide (row = 0))
  have hselected : ∀ (v : Places) (hv : ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})),
      ∃ Fsel : F4RationalGradedFamilyR31.Data (normalInPreimage phi b0) (outerLift phi b0)
          (2 ^ (a0 + 1)) D
          (F4RationalLocalScalarJoinR32.eigenvalue
            (F4RationalCompletedLocalReturnsR32.localEmbedding K hK hI
              i8 (sigma := sigma) (hr := hr) alpha v)
            f (decide (row = 0))) (thetaK v hv),
        (∑ i, (-1 : ℤ) ^ Fsel.degree i * (Fsel.multiplicity i : ℤ)) =
          (if row = 1 then 3 else 1) := by
    intro v hv
    let iK := F4RationalCompletedLocalReturnsR32.localEmbedding K hK hI
      i8 (sigma := sigma) (hr := hr) alpha v
    fin_cases row
    · simpa [F4RationalLocalScalarJoinR32.eigenvalue] using!
        F4NativePolynomialFamilySelectionR32.minus_selected_data
          (normalInPreimage phi b0) (outerLift phi b0) (2 ^ (a0 + 1)) D
          iK f (M v hv) (thetaK v hv) hfpos (hM v hv) (raw v hv) (htrace v hv)
    · simpa [F4RationalLocalScalarJoinR32.eigenvalue] using!
        F4NativePolynomialFamilySelectionR32.first_plus_selected_data
          (normalInPreimage phi b0) (outerLift phi b0) (2 ^ (a0 + 1)) D
          iK f (M v hv) (thetaK v hv) hfpos (hM v hv) (raw v hv) (htrace v hv)
    · simpa [F4RationalLocalScalarJoinR32.eigenvalue] using!
        F4NativePolynomialFamilySelectionR32.second_plus_selected_data
          (normalInPreimage phi b0) (outerLift phi b0) (2 ^ (a0 + 1)) D
          iK f (M v hv) (thetaK v hv) hfpos (hM v hv) (raw v hv) (htrace v hv)
  choose families hd using hselected
  have hd0 : (if row = 1 then (3 : ℤ) else 1) ≠ 0 := by
    split_ifs <;> decide
  have hcoprime : (if row = 1 then (3 : ℤ) else 1).natAbs.Coprime (2 ^ (a0 + 1)) := by
    split_ifs
    · exact (by decide : Nat.Coprime 3 2).pow_right (a0 + 1)
    · exact Nat.coprime_one_left _
  exact F4RationalCuspidalConclusionR32.Internal.from_local_families
    (sigma := sigma) (hr := hr) K hK hI i8 alpha chi models hphi hchi hinv finish
    a0 b0 (decide (row = 0)) D hf hb halpha thetaK families
    hA hH hN2 hQ2 htheta hcompare (if row = 1 then 3 else 1) hd hd0 hcoprime

end Internal

private theorem original_finish
    (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L] [IsAlgClosed L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma0 : End G)
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hDomain : FiniteModelSteinbergR11.Domain F L G sigma0)
    (f : ℕ) (hr : 0 < 2 * f)
    [Fintype (fixed (pointEnd L sigma0) (2 * f))]
    (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition (pointEnd L sigma0) f hr)
    (z : fixed (pointEnd L sigma0) 1) (hz : orderOf z = 8)
    (chi : Irr (fixed (pointEnd L sigma0) (2 * f))) (hchi : chi.field = ⊥)
    (hinv : ∀ g : fixed (pointEnd L sigma0) (2 * f),
      chi (automorphism (pointEnd L sigma0) (2 * f) hr g) = chi g)
    (alpha : cyclotomicClosureˣ)
    (models : F4RationalCuspidalGlobalR31.Models
      (sigma := pointEnd L sigma0) (hr := hr) alpha)
    (negative : Bool)
    (halpha : if negative then (alpha : cyclotomicClosure) ^ (2 * f) = -1 else alpha = 1)
    (hA : BrauerRealisationInput (Ambient (automorphism (pointEnd L sigma0) (2 * f) hr)))
    (hH : ∀ H : Subgroup (Ambient (automorphism (pointEnd L sigma0) (2 * f) hr)),
      BrauerRealisationInput H)
    (hjoined : F4RationalCuspidalGlobalR31.JoinedLocalReturns
      (sigma := pointEnd L sigma0) (hr := hr) alpha chi models hA) :
    F4OriginalCoxeterMatchedR30.Conclusion (pointEnd L sigma0) f hr chi := by
  cases negative with
  | false =>
      have ha : alpha = 1 := halpha
      subst alpha
      exact F4RationalCuspidalMatchedR31.positive_matched
        (pointEnd L sigma0) f hr A z hz chi hchi hinv models hA hH hjoined
  | true =>
      have hp : (alpha : cyclotomicClosure) ^ (2 * f) = -1 := halpha
      have hc : ((alpha : cyclotomicClosure) : ℂ) ^ (2 * f) = -1 := by
        simpa using congrArg (fun x : cyclotomicClosure => (x : ℂ)) hp
      exact F4RationalCuspidalMatchedR31.negative_matched
        F L G sigma0 hLang hDomain f hr A z hz alpha hc chi hchi hinv
        models hA hH hjoined

/-- The three original rows, with root and primary factors internally chosen. -/
abbrev from_full_weight_families
  (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L] [IsAlgClosed L]
  (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma0 : End G)
  (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
  (hDomain : FiniteModelSteinbergR11.Domain F L G sigma0)
  (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed (pointEnd L sigma0) (2 * f))]
  (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition (pointEnd L sigma0) f hr)
  (z : fixed (pointEnd L sigma0) 1) (hz : orderOf z = 8)
  (chi : Irr (fixed (pointEnd L sigma0) (2 * f))) (hchi : chi.field = ⊥)
  (hinv : ∀ g : fixed (pointEnd L sigma0) (2 * f),
    chi (automorphism (pointEnd L sigma0) (2 * f) hr g) = chi g)
  (row : Fin 3)
  (models : F4RationalCuspidalGlobalR31.Models
    (sigma := pointEnd L sigma0) (hr := hr)
      (root f hr (decide (row = 0)))) {B : Type*} :=
  Internal.from_full_weight_families
    (B := B) (sigma := pointEnd L sigma0) (hr := hr)
    (cyclotomicField 8) (cyclotomicField_le_closure (by decide : 0 < 8))
    eighth_I_mem (AlgHom.id ℚ (cyclotomicField 8)) chi row models A.order hchi hinv
    (P := F4OriginalCoxeterMatchedR30.Conclusion (pointEnd L sigma0) f hr chi)
    (original_finish F L G sigma0 hLang hDomain f hr A z hz chi hchi hinv
      (root f hr (decide (row = 0))) models)

end Feit.F4RationalCuspidalRawConclusionR32
