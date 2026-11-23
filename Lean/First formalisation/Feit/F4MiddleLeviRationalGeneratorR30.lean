import Feit.CarterCoefficientCommutantBaseChangeR18
import Feit.CarterCoefficientUnitOverR16
import Feit.CarterCoefficientSupportLineR16

/-! A prescribed positive supported generator on the original complex
coinduced space descends to the same rational source model. The raw coefficient
unit, the normalizing scalar, and the rational generator are constructed.
The genuine relative representative, support, positive quadratic and original
source realization are the existing HC boundary. Fullness, braids and the
exceptional permutation are separate consumers; no square root is assumed. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.F4MiddleLeviRationalGeneratorR30
open Representation ParabolicLeviProjectionR13 CarterCoefficientIntertwinerR15

variable {G : Type*} [Group G] [Fintype G]
  (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal] {d : ℕ}
  (rhoQ : Representation ℚ L (Fin d → ℚ))
  (rho : Representation ℂ L (Fin d → ℂ))
  [hirr : IsIrreducible (coordinateScalarExtension (algebraMap ℚ ℂ) rhoQ)]
  (e : Representation.Equiv (coordinateScalarExtension (algebraMap ℚ ℂ) rhoQ) rho)
  (n : G) (hn : n ∈ Subgroup.normalizer (L : Set G))
  (hout : n ∉ P) (hinter : U.map (MulAut.conj n⁻¹).toMonoidHom ⊓ P ≤ U)
  (hchar : ∀ l : L, rho.character (inverseLeviAction L n hn l) = rho.character l)

local notation "RQ" => coind P.subtype (inflate P L U hLP hUP hdis hfactor rhoQ)
local notation "RC" => coind P.subtype (inflate P L U hLP hUP hdis hfactor rho)
local notation "EQ" => CarterCoefficientCommutantBaseChangeR18.comparison
  P L U hLP hUP hdis hfactor rhoQ rho e
local notation "E" => CarterNormalizedCoefficientComparisonR18.comparison
  P L U hLP hUP hdis hfactor rhoQ rho e

include hirr hout hinter hchar in
theorem exists_same_rational_generator (A : IntertwiningMap RC RC)
    (hA : A ∈ CarterCoefficientSupportSpaceR16.supportSpace P
      (inflate P L U hLP hUP hdis hfactor rho) n)
    (hne : A ≠ 0) (q : ℚ) (hq : 1 < q)
    (hquad : A.toLinearMap ^ 2 =
      ((q : ℂ) - 1) • A.toLinearMap + (q : ℂ) • 1) :
    ∃ B : IntertwiningMap RQ RQ, B ≠ 0 ∧
      B.toLinearMap ^ 2 = (q - 1) • B.toLinearMap + q • 1 ∧
      EQ (1 ⊗ₜ[ℚ] B) = A ∧
      ∃ S : (Module.End ℚ (Fin d → ℚ))ˣ,
      ∃ hS : ∀ (l : L) (v : Fin d → ℚ),
        S.val (rhoQ (inverseLeviAction L n hn l) v) = rhoQ l (S.val v),
      ∃ c : ℚ, c ≠ 0 ∧
        B = c • coefficientThetaMap P L U hLP hUP hdis hfactor rhoQ n hn S.val hS := by
  let rhoC := coordinateScalarExtension (algebraMap ℚ ℂ) rhoQ
  have hcharQ (l : L) : rhoC.character (inverseLeviAction L n hn l) =
      rhoC.character l := by
    exact (congrFun (Representation.char_iso e) _).trans
      ((hchar l).trans (congrFun (Representation.char_iso e) l).symm)
  obtain ⟨S, hS⟩ := CarterCoefficientUnitOverR16.exists_coefficient_unit
    (algebraMap ℚ ℂ) L rhoQ n hn hcharQ
  letI : IsIrreducible rho := by
    rw [Representation.irreducible_iff_isSimpleModule_asModule]
    let E₀ : rho.asModule ≃ₗ[MonoidAlgebra ℂ L] rhoC.asModule :=
      LinearEquiv.ofBijective
        (IntertwiningMap.equivLinearMapAsModule rho rhoC e.symm.toIntertwiningMap)
        e.symm.bijective
    exact IsSimpleModule.congr E₀
  let SC := CarterNormalizedCoefficientComparisonR18.originalUnit L rhoQ rho e S
  have hSC : ∀ (l : L) (v : Fin d → ℂ),
      SC.val (rho (inverseLeviAction L n hn l) v) = rho l (SC.val v) :=
    CarterNormalizedCoefficientComparisonR18.original_covariance L rhoQ rho e n hn S hS
  let BQ := coefficientThetaMap P L U hLP hUP hdis hfactor rhoQ n hn S.val hS
  let BC := CarterNormalizedCoefficientComparisonR18.originalOperator
    P L U hLP hUP hdis hfactor rhoQ rho e n hn S hS
  obtain ⟨c, hcA⟩ := CarterCoefficientSupportLineR16.exists_scalar_of_support
    P L U hLP hUP hdis hfactor rho n hn SC hSC hinter A hA
  have hc : c ≠ 0 := by
    intro hz
    apply hne
    simpa only [hz, zero_smul] using hcA
  have hline : A.toLinearMap = c • BC.toLinearMap :=
    congrArg (fun T : IntertwiningMap RC RC => T.toLinearMap) hcA
  have hE : (E).conjAlgEquiv ℂ (BQ.toLinearMap.baseChange ℂ) = BC.toLinearMap :=
    CarterNormalizedCoefficientComparisonR18.raw_conjugate
      P L U hLP hUP hdis hfactor rhoQ rho e n hn S hS
  letI : Nontrivial rhoC.asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ L) rhoC.asModule
  letI : Nontrivial (Fin d → ℂ) := rhoC.asModuleEquiv.symm.nontrivial
  have hd : 0 < d := by
    simpa only [Module.finrank_fin_fun] using
      (Module.finrank_pos (R := ℂ) (M := Fin d → ℂ))
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  letI : Nontrivial (coindV P.subtype (inflate P L U hLP hUP hdis hfactor rhoQ)) :=
    Function.Injective.nontrivial (CoinductionSupport.supportedUnit_injective P
      (inflate P L U hLP hUP hdis hfactor rhoQ))
  have hzeroC : LinearMap.trace ℂ _ BC.toLinearMap = 0 :=
    CarterCoefficientTraceZeroR16.trace_coefficientThetaMap
      P L U hLP hUP hdis hfactor rho n hn SC.val hSC hout
  have hzero : LinearMap.trace ℚ _ BQ.toLinearMap = 0 := by
    apply (algebraMap ℚ ℂ).injective
    rw [map_zero]
    rw [← hE] at hzeroC
    change LinearMap.trace ℂ _ ((E).conj (BQ.toLinearMap.baseChange ℂ)) = 0 at hzeroC
    rw [LinearMap.trace_conj', LinearMap.trace_baseChange] at hzeroC
    exact hzeroC
  have hquadBase : (c • BQ.toLinearMap.baseChange ℂ) ^ 2 =
      (algebraMap ℚ ℂ q - 1) • (c • BQ.toLinearMap.baseChange ℂ) +
        algebraMap ℚ ℂ q • 1 := by
    apply ((E).conjAlgEquiv ℂ).injective
    rw [hline] at hquad
    simpa only [map_pow, map_smul, map_add, map_one, hE, map_ratCast, eq_ratCast] using hquad
  obtain ⟨cQ, hcQ, hmap, _, hquadQ⟩ :=
    QuadraticNormalizationDescentR16.scalar_and_quadratic_descend BQ.toLinearMap hzero q
      (ne_of_gt (lt_trans zero_lt_one hq)) (ne_of_gt hq) c hc hquadBase
  let B : IntertwiningMap RQ RQ := cQ • BQ
  have hcompare : EQ (1 ⊗ₜ[ℚ] B) = A := by
    apply IntertwiningMap.ext
    rw [CarterCoefficientCommutantBaseChangeR18.comparison_one_tmul_toLinearMap]
    change (E).conj ((cQ • BQ.toLinearMap).baseChange ℂ) = A.toLinearMap
    rw [CarterNormalizedCoefficientComparisonR18.normalized_conjugate
      P L U hLP hUP hdis hfactor rhoQ rho e n hn S hS cQ, hmap]
    exact hline.symm
  refine ⟨B, ?_, hquadQ, hcompare, S, hS, cQ, hcQ, rfl⟩
  intro hz
  apply hne
  simpa only [hz, TensorProduct.tmul_zero, map_zero] using hcompare.symm

end Feit.F4MiddleLeviRationalGeneratorR30
