import Feit.F4MiddleLeviRationalSourceR30
import Feit.CarterCoefficientCommutantBaseChangeR18

/-! The same rational exceptional source map and its prescribed complex model
give compatible inverse-pullback operators on the actual coinduced spaces.
The fixed coefficient comparison transports their conjugation, so a complex
operator equality reflects to the rational commutant. No finite-order rational
extension or Hecke/constituent permutation is an input or conclusion. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.F4MiddleLeviRationalTransportR31
open Representation ParabolicLeviProjectionR13
open CoinducedAutomorphismTransportR13 (subgroupEquiv)

section Comparison
variable {G : Type*} [Group G] [Fintype G]
  (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal] {d : ℕ}
  (rhoQ : Representation ℚ L (Fin d → ℚ))
  (rho : Representation ℂ L (Fin d → ℂ))
  (e : Representation.Equiv (coordinateScalarExtension (algebraMap ℚ ℂ) rhoQ) rho)

local notation "QP" => inflate P L U hLP hUP hdis hfactor rhoQ
local notation "CP" => inflate P L U hLP hUP hdis hfactor rho
local notation "RQ" => coind P.subtype QP
local notation "RC" => coind P.subtype CP
local notation "E" => CarterNormalizedCoefficientComparisonR18.comparison
  P L U hLP hUP hdis hfactor rhoQ rho e
local notation "EQ" => CarterCoefficientCommutantBaseChangeR18.comparison
  P L U hLP hUP hdis hfactor rhoQ rho e

theorem comparison_reflects (B B' : IntertwiningMap RQ RQ)
    (h : EQ (1 ⊗ₜ[ℚ] B) = EQ (1 ⊗ₜ[ℚ] B')) : B = B' := by
  apply IntertwiningMap.ext
  apply LinearMap.baseChangeHom_injective ℚ
    (coindV P.subtype QP) ℂ
  apply (E).conj.injective
  exact (CarterCoefficientCommutantBaseChangeR18.comparison_one_tmul_toLinearMap
    P L U hLP hUP hdis hfactor rhoQ rho e B).symm.trans
      ((congrArg IntertwiningMap.toLinearMap h).trans
        (CarterCoefficientCommutantBaseChangeR18.comparison_one_tmul_toLinearMap
          P L U hLP hUP hdis hfactor rhoQ rho e B'))

variable (a : MulAut G) (hP : P.map a.toMonoidHom = P)
  (TQ : (Fin d → ℚ) ≃ₗ[ℚ] (Fin d → ℚ))
  (TC : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))
  (hQ : ∀ (p : P) v, TQ (inflate P L U hLP hUP hdis hfactor rhoQ p v) =
    inflate P L U hLP hUP hdis hfactor rhoQ (subgroupEquiv a P P hP p) (TQ v))
  (hC : ∀ (p : P) v, TC (inflate P L U hLP hUP hdis hfactor rho p v) =
    inflate P L U hLP hUP hdis hfactor rho (subgroupEquiv a P P hP p) (TC v))
  (hmodel : TC = e.toLinearEquiv.symm.trans
    ((coordinateEquivScalarExtension (algebraMap ℚ ℂ) TQ).trans e.toLinearEquiv))

local notation "UQ" => CoinducedAutomorphismSupportR24.transportUnit a P hP QP TQ hQ
local notation "UC" => CoinducedAutomorphismSupportR24.transportUnit a P hP CP TC hC

include hmodel in
theorem source_model_commutes (v : Fin d → ℂ) :
    e (CoinducedTransportBaseChangeR13.operator (F := ℂ) TQ.toLinearMap v) = TC (e v) := by
  rw [hmodel]
  change e (coordinateEquivScalarExtension (algebraMap ℚ ℂ) TQ v) =
    e (coordinateEquivScalarExtension (algebraMap ℚ ℂ) TQ (e.symm (e v)))
  rw [Representation.Equiv.symm_apply_apply]

include hmodel in
theorem transport_natural (x : ℂ ⊗[ℚ] coindV P.subtype QP) :
    E ((UQ).val.baseChange ℂ x) = (UC).val (E x) := by
  let E0 := CarterCoefficientBaseChangeR16.coinducedEquiv
    (F := ℂ) P L U hLP hUP hdis hfactor rhoQ
  let E1 := CarterCoefficientComparisonR18.coinducedEquiv
    P L U hLP hUP hdis hfactor
      (coordinateScalarExtension (algebraMap ℚ ℂ) rhoQ) rho e
  change E1 (E0 ((CoinducedCoefficientTransportR13.map a P P hP QP QP
    TQ.toLinearMap hQ).baseChange ℂ x)) = (UC).val (E1 (E0 x))
  apply Subtype.ext
  funext g
  have hn := CoinducedTransportBaseChangeR13.transport_natural
    (F := ℂ) a P P hP QP QP TQ.toLinearMap hQ x
  have hv := congrArg
    (fun y : coindV P.subtype (coordinateScalarExtension (algebraMap ℚ ℂ) QP) =>
      e (y.val g)) hn
  exact hv.trans (source_model_commutes L rhoQ rho e TQ TC hmodel
    ((E0 x).val (a.symm g)))

include hmodel in
theorem transport_conjugate : (E).conjAlgEquiv ℂ ((UQ).val.baseChange ℂ) = (UC).val := by
  apply LinearMap.ext
  intro v
  change E ((UQ).val.baseChange ℂ ((E).symm v)) = (UC).val v
  rw [transport_natural P L U hLP hUP hdis hfactor rhoQ rho e a hP TQ TC hQ hC hmodel,
    LinearEquiv.apply_symm_apply]

include hmodel in
theorem transport_inverse_conjugate :
    (E).conjAlgEquiv ℂ ((UQ).inv.baseChange ℂ) = (UC).inv := by
  have hmul : (UC).val * (E).conjAlgEquiv ℂ ((UQ).inv.baseChange ℂ) = 1 := by
    rw [← transport_conjugate P L U hLP hUP hdis hfactor rhoQ rho e a hP TQ TC hQ hC hmodel,
      ← map_mul, ← LinearMap.baseChange_mul, Units.val_inv,
      LinearMap.baseChange_one, map_one]
  calc
    _ = ((UC).inv * (UC).val) * (E).conjAlgEquiv ℂ ((UQ).inv.baseChange ℂ) := by
      rw [Units.inv_val, one_mul]
    _ = (UC).inv * ((UC).val * (E).conjAlgEquiv ℂ ((UQ).inv.baseChange ℂ)) := mul_assoc _ _ _
    _ = (UC).inv := by rw [hmul, mul_one]

include hmodel in
theorem commutant_conjugate (B : IntertwiningMap RQ RQ) :
    EQ (1 ⊗ₜ[ℚ] CoinducedAutomorphismSupportR24.conjugate a P hP QP TQ hQ B) =
      CoinducedAutomorphismSupportR24.conjugate a P hP CP TC hC (EQ (1 ⊗ₜ[ℚ] B)) := by
  apply IntertwiningMap.ext
  rw [CarterCoefficientCommutantBaseChangeR18.comparison_one_tmul_toLinearMap]
  change (E).conjAlgEquiv ℂ (((UQ).val * B.toLinearMap * (UQ).inv).baseChange ℂ) =
    (UC).val * (EQ (1 ⊗ₜ[ℚ] B)).toLinearMap * (UC).inv
  rw [LinearMap.baseChange_mul, LinearMap.baseChange_mul, map_mul, map_mul,
    transport_conjugate P L U hLP hUP hdis hfactor rhoQ rho e a hP TQ TC hQ hC hmodel,
    transport_inverse_conjugate P L U hLP hUP hdis hfactor rhoQ rho e a hP TQ TC hQ hC hmodel,
    CarterCoefficientCommutantBaseChangeR18.comparison_one_tmul_toLinearMap]
  rfl

include hmodel in
theorem conjugate_reflects (B B' : IntertwiningMap RQ RQ)
    (A A' : IntertwiningMap RC RC)
    (hB : EQ (1 ⊗ₜ[ℚ] B) = A) (hB' : EQ (1 ⊗ₜ[ℚ] B') = A')
    (hconj : CoinducedAutomorphismSupportR24.conjugate a P hP CP TC hC A = A') :
    CoinducedAutomorphismSupportR24.conjugate a P hP QP TQ hQ B = B' := by
  apply comparison_reflects P L U hLP hUP hdis hfactor rhoQ rho e
  rw [commutant_conjugate P L U hLP hUP hdis hfactor rhoQ rho e a hP TQ TC hQ hC hmodel,
    hB, hB', hconj]
end Comparison

section Original
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : StandardLeviSplits C) (J : Finset I) (hJ : J ⊆ b.support)
  (a : MulAut G)
  (hP : (C.parabolic b J).map a.toMonoidHom = C.parabolic b J)
  (hL : (C.levi J).map a.toMonoidHom = C.levi J)
  (hU : ∀ x ∈ C.radical b J, a x ∈ C.radical b J)
  {d : ℕ} (rhoQ : Representation ℚ (C.levi J) (Fin d → ℚ))
  (TQ : (Fin d → ℚ) ≃ₗ[ℚ] (Fin d → ℚ))
  (hQ : ∀ l v, TQ (rhoQ l v) =
    rhoQ (subgroupEquiv a (C.levi J) (C.levi J) hL l) (TQ v))

include hU hQ in
theorem original_inflated_covariance (x : C.parabolic b J) (v : Fin d → ℚ) :
    TQ ((rhoQ.comp (hgeo.full J hJ).projection) x v) =
      (rhoQ.comp (hgeo.full J hJ).projection)
        (subgroupEquiv a (C.parabolic b J) (C.parabolic b J) hP x) (TQ v) := by
  change TQ (rhoQ ((hgeo.full J hJ).projection x) v) =
    rhoQ ((hgeo.full J hJ).projection
      (subgroupEquiv a (C.parabolic b J) (C.parabolic b J) hP x)) (TQ v)
  rw [F4MiddleLeviRationalSourceR30.original_projection_covariance C hgeo J hJ a hP hL hU]
  exact hQ _ _
end Original
end Feit.F4MiddleLeviRationalTransportR31
