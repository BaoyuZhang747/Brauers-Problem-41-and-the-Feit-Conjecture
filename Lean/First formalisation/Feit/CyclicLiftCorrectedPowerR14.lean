import Feit.CyclicLiftCarrierPowerR14
import Mathlib.Algebra.Group.Commute.Units

/-! The actual corrected operator power on the original coinduced carrier.
Fixing the original representative derives the needed commutation; right
translation then cancels the source-period factor. The ordered averages remain
explicit, with no gallery-collapse, invertibility, or period premise. -/
noncomputable section
namespace Feit.CyclicLiftCorrectedPowerR14
open ParabolicLeviProjectionR13 (inflate)
open RadicalAverageProductCompositionR14 (average)
open RadicalAverageIterateR14 (orderedAverages)
open CyclicLiftSourceTransportR14 (action)
open CyclicLiftGeometryR14 (lift)

variable {K S V : Type*} [Field K] [CharZero K] [Group S] [Fintype S]
  [AddCommGroup V] [Module K V]

theorem orderedAverages_right (a : MulAut S) (U : Subgroup S) (m : ℕ)
    (g : S) (f : S → V) :
    orderedAverages (K := K) a U m (fun x => f (x * g)) =
      fun x => orderedAverages (K := K) a U m f (x * g) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    change orderedAverages (K := K) a U m
        (average (K := K) (U.map (a ^ m).toMonoidHom) (fun x => f (x * g))) =
      fun x => orderedAverages (K := K) a U m
        (average (K := K) (U.map (a ^ m).toMonoidHom) f) (x * g)
    have h : average (K := K) (U.map (a ^ m).toMonoidHom) (fun x => f (x * g)) =
        fun x => average (K := K) (U.map (a ^ m).toMonoidHom) f (x * g) := by
      funext x
      simp only [RadicalAverageProductCompositionR14.average_apply, mul_assoc]
    rw [h]
    exact ih (average (K := K) (U.map (a ^ m).toMonoidHom) f)

variable (L P U Q W : Subgroup S)
  (hLP : L ≤ P) (hUP : U ≤ P) (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : S) = l * u)
  [(U.subgroupOf P).Normal]
  (hLQ : L ≤ Q) (hWQ : W ≤ Q) (hdis' : L ⊓ W = ⊥)
  (hfactor' : ∀ q : Q, ∃ l : L, ∃ w : W, (q : S) = l * w)
  [(W.subgroupOf Q).Normal] (ρ : Representation K L V)
  (phi : MulAut S) (n : S)
  (hL : L.map phi.toMonoidHom = L)
  (hn : n ∈ Subgroup.normalizer (L : Set S))
  (Ξ : Representation K (CyclicLiftQuotientR14.carrier phi L n) V)
  (hext : ∀ l : L, Ξ (CyclicLiftSourceTransportR14.lowerHom phi L n l) = ρ l)
  (hPQ : P.map (action phi (lift phi n)).toMonoidHom = Q)
  (hUW : ∀ x ∈ U, action phi (lift phi n) x ∈ W)

local notation "ρP" => inflate P L U hLP hUP hdis hfactor ρ
local notation "RP" => Representation.coind P.subtype ρP
local notation "CP" => Representation.coindV P.subtype ρP
local notation "J" => CyclicLiftCorrectedCarrierR14.averaged L P U Q W hLP hUP hdis
  hfactor hLQ hWQ hdis' hfactor' ρ phi n hL hn Ξ hext hPQ hUW
local notation "D" => CyclicLiftCorrectedCarrierR14.corrected L P U Q W hLP hUP hdis
  hfactor hLQ hWQ hdis' hfactor' ρ phi n hL hn Ξ hext hPQ hUW

theorem averaged_commute (s : ℚ) (hfix : phi n = n) : Commute (J s) (RP n) := by
  have ha : action phi (lift phi n) n = n := by
    rw [CyclicLiftSourceTransportR14.action_lift]
    change n * phi n * n⁻¹ = n
    rw [hfix, mul_inv_cancel_right]
  change (J s) * RP n = RP n * J s
  apply LinearMap.ext
  intro f
  change J s (RP n f) = RP n (J s f)
  rw [CyclicLiftCorrectedCarrierR14.averaged_right, ha]

theorem corrected_pow (s : ℚ) (hfix : phi n = n) (m : ℕ) :
    D s ^ m = RP ((n ^ m)⁻¹) * J s ^ m := by
  have hc : Commute (RP n⁻¹) (J s) := by
    have h := Commute.units_inv_left (u := Representation.asGroupHom RP n)
      (averaged_commute L P U Q W hLP hUP hdis hfactor hLQ hWQ hdis' hfactor'
        ρ phi n hL hn Ξ hext hPQ hUW s hfix).symm
    simpa only [← map_inv, Representation.asGroupHom_apply] using h
  change (RP n⁻¹ * J s) ^ m = _
  rw [hc.mul_pow, ← map_pow, inv_pow]

theorem corrected_source_period (s : ℚ) (r : ℕ)
    (horder : orderOf phi = r) (hfix : phi n = n) (hpow : n ^ r ∈ L) (f : CP) :
    ((D s ^ r) f).val = ((s ^ r : ℚ) : K) •
      orderedAverages (K := K) (action phi (lift phi n)) U r f.val := by
  rw [corrected_pow L P U Q W hLP hUP hdis hfactor hLQ hWQ hdis' hfactor'
    ρ phi n hL hn Ξ hext hPQ hUW s hfix r]
  funext x
  change ((J s ^ r) f).val (x * (n ^ r)⁻¹) =
    ((s ^ r : ℚ) : K) • orderedAverages (K := K) (action phi (lift phi n)) U r f.val x
  rw [CyclicLiftCarrierPowerR14.averaged_source_period L P U Q W hLP hUP hdis hfactor
    hLQ hWQ hdis' hfactor' ρ phi n hL hn Ξ hext hPQ hUW s r horder hfix hpow f]
  change ((s ^ r : ℚ) : K) • orderedAverages (K := K) (action phi (lift phi n)) U r
    (fun y => f.val (y * n ^ r)) (x * (n ^ r)⁻¹) = _
  rw [orderedAverages_right]
  simp only [mul_assoc, inv_mul_cancel, mul_one]

end Feit.CyclicLiftCorrectedPowerR14
