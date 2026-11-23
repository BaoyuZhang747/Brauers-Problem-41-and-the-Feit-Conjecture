import Feit.CyclicLiftInflatedSourceR14
import Feit.InflatedCarterThetaR14
import Feit.CyclicLiftCarterFormulaR14

/-! Actual averaged and corrected operators on the original coinduced carrier.
The chosen extension supplies transport; inflation supplies return landing.
No inverse, gallery period, or desired extension operator is assumed. -/
noncomputable section
namespace Feit.CyclicLiftCorrectedCarrierR14
open ParabolicLeviProjectionR13 (inflate inflate_levi inflate_radical)
open RadicalAverageProductCompositionR14 (average)
open CyclicLiftSourceTransportR14 (action sourceUnit raw)
open CyclicLiftGeometryR14 (lift)

variable {K S V : Type*} [Field K] [CharZero K] [Group S] [Fintype S]
  [AddCommGroup V] [Module K V]
  (L P U Q W : Subgroup S)
  (hLP : L ≤ P) (hUP : U ≤ P) (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : S) = l * u)
  [(U.subgroupOf P).Normal]
  (hLQ : L ≤ Q) (hWQ : W ≤ Q) (hdis' : L ⊓ W = ⊥)
  (hfactor' : ∀ q : Q, ∃ l : L, ∃ w : W, (q : S) = l * w)
  [(W.subgroupOf Q).Normal] (ρ : Representation K L V)

local notation "ρP" => inflate P L U hLP hUP hdis hfactor ρ
local notation "ρQ" => inflate Q L W hLQ hWQ hdis' hfactor' ρ
local notation "RP" => Representation.coind P.subtype ρP
local notation "RQ" => Representation.coind Q.subtype ρQ
local notation "CP" => Representation.coindV P.subtype ρP
local notation "CQ" => Representation.coindV Q.subtype ρQ

def returnAverage (s : ℚ) : Representation.IntertwiningMap RQ RP :=
  (s : K) • ((Nat.card U : K)⁻¹ •
    CoinducedRadicalFieldR13.transfer Q P L U ρQ ρP hLQ hLP hUP
      (hLP.trans (Subgroup.le_normalizer_of_normal_subgroupOf hUP)) hfactor
      (fun l => by rw [inflate_levi, inflate_levi])
      (fun u => inflate_radical P L U hLP hUP hdis hfactor ρ u))

theorem returnAverage_value (s : ℚ) (f : CQ) :
    (returnAverage L P U Q W hLP hUP hdis hfactor hLQ hWQ hdis' hfactor' ρ s f).val =
      ((s : K) • average (K := K) U) f.val := rfl

variable (phi : MulAut S) (n : S)
  (hL : L.map phi.toMonoidHom = L)
  (hn : n ∈ Subgroup.normalizer (L : Set S))
  (Ξ : Representation K (CyclicLiftQuotientR14.carrier phi L n) V)
  (hext : ∀ l : L, Ξ (CyclicLiftSourceTransportR14.lowerHom phi L n l) = ρ l)
  (hPQ : P.map (action phi (lift phi n)).toMonoidHom = Q)
  (hUW : ∀ x ∈ U, action phi (lift phi n) x ∈ W)

local notation "E" => CyclicLiftInflatedSourceR14.coinducedEquiv phi L n hL hn Ξ ρ hext
  P U Q W hLP hUP hdis hfactor hLQ hWQ hdis' hfactor' hPQ hUW

def averaged (s : ℚ) : Module.End K CP :=
  (returnAverage L P U Q W hLP hUP hdis hfactor hLQ hWQ hdis' hfactor' ρ s).toLinearMap.comp
    (E).toLinearEquiv.toLinearMap

local notation "J" => averaged L P U Q W hLP hUP hdis hfactor hLQ hWQ hdis' hfactor'
  ρ phi n hL hn Ξ hext hPQ hUW

theorem averaged_value (s : ℚ) (f : CP) :
    (J s f).val = ((s : K) • average (K := K) U) (raw phi L n Ξ f.val) := rfl

theorem averaged_right (s : ℚ) (g : S) (f : CP) :
    J s (RP g f) = RP (action phi (lift phi n) g) (J s f) := by
  change returnAverage L P U Q W hLP hUP hdis hfactor hLQ hWQ hdis' hfactor' ρ s
      (E (RP g f)) = _
  rw [CyclicLiftInflatedSourceR14.coinducedEquiv_right]
  exact LinearMap.congr_fun
    ((returnAverage L P U Q W hLP hUP hdis hfactor hLQ hWQ hdis' hfactor' ρ s).isIntertwining'
      (action phi (lift phi n) g)) (E f)

def corrected (s : ℚ) : Module.End K CP := (RP n⁻¹).comp (J s)

local notation "D" => corrected L P U Q W hLP hUP hdis hfactor hLQ hWQ hdis' hfactor'
  ρ phi n hL hn Ξ hext hPQ hUW

theorem corrected_right (s : ℚ) (g : S) (f : CP) :
    D s (RP g f) = RP (phi g) (D s f) := by
  change RP n⁻¹ (J s (RP g f)) = RP (phi g) (RP n⁻¹ (J s f))
  rw [averaged_right]
  have hg : n⁻¹ * action phi (lift phi n) g = phi g * n⁻¹ := by
    rw [CyclicLiftSourceTransportR14.action_lift]
    change n⁻¹ * (n * phi g * n⁻¹) = _
    simp only [mul_assoc, inv_mul_cancel_left]
  change (RP n⁻¹ * RP (action phi (lift phi n) g)) (J s f) =
    (RP (phi g) * RP n⁻¹) (J s f)
  rw [← map_mul, ← map_mul, hg]

theorem corrected_value (s : ℚ) (f : CP) :
    (D s f).val = CarterThetaCoefficientReturnR14.rationalTheta (K := K) U n s
      (RadicalSemilinearReturnR13.transport phi (sourceUnit phi L n Ξ).val f.val) := by
  exact LinearMap.congr_fun (CyclicLiftCarterFormulaR14.source_formula phi L U n Ξ s) f.val

theorem raw_left_invariant (f : CP) (w : W) (x : S) :
    (E f).val ((w : S) * x) = (E f).val x :=
  InflatedCarterThetaR14.coind_left_invariant Q L W hLQ hWQ hdis' hfactor' ρ (E f) w x

include hL hn hext hPQ hUW in
theorem averaged_reduced (s : ℚ) (D₀ H : Subgroup S)
    (hD₀U : D₀ ≤ U) (hHU : H ≤ U) (hDH : D₀ ⊓ H = ⊥)
    (hprod : ∀ u : U, ∃ d : D₀, ∃ h : H, (u : S) = d * h)
    (hD₀W : D₀ ≤ W) (f : CP) :
    (J s f).val = ((s : K) • average (K := K) H) (raw phi L n Ξ f.val) := by
  rw [averaged_value]
  have hf : average (K := K) D₀ (raw phi L n Ξ f.val) = raw phi L n Ξ f.val :=
    RadicalThetaReductionR14.average_fixed D₀ (raw phi L n Ξ f.val)
      (fun d x => raw_left_invariant L P U Q W hLP hUP hdis hfactor hLQ hWQ hdis' hfactor'
        ρ phi n hL hn Ξ hext hPQ hUW f ⟨d, hD₀W d.property⟩ x)
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hp := RadicalAverageProductCompositionR14.average_comp_reverse
    (K := K) (M := V) D₀ H U hD₀U hHU hDH hprod
  change (s : K) • average (K := K) U (raw phi L n Ξ f.val) = _
  rw [← hp]
  change (s : K) • average (K := K) H (average (K := K) D₀ (raw phi L n Ξ f.val)) = _
  rw [hf]
  rfl

end Feit.CyclicLiftCorrectedCarrierR14
