import Feit.CyclicLiftCorrectedCarrierR14
import Feit.RadicalAverageIterateR14

/-! Powers of the actual averaged operator on the original coinduced carrier.
The inclusion transfers the ambient ordered-average identity. At the original
source period the raw factor is the actual right action. No gallery collapse,
invertibility, or normalized period is assumed. -/
noncomputable section
namespace Feit.CyclicLiftCarrierPowerR14
open ParabolicLeviProjectionR13 (inflate inflate_levi)
open RadicalAverageProductCompositionR14 (average)
open RadicalSemilinearReturnR13 (transport)
open RadicalAverageIterateR14 (orderedAverages)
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

theorem averaged_pow_value (s : ℚ) (m : ℕ) (f : CP) :
    (((J s) ^ m) f).val =
      ((((s : K) • average (K := K) U).comp (raw phi L n Ξ)) ^ m) f.val := by
  have h : (((s : K) • average (K := K) U).comp (raw phi L n Ξ)).comp
      (Representation.coindV P.subtype ρP).subtype =
        (Representation.coindV P.subtype ρP).subtype.comp (J s) := rfl
  exact (LinearMap.congr_fun (Module.End.commute_pow_left_of_commute h m) f).symm

theorem averaged_pow_ordered (s : ℚ) (m : ℕ) (f : CP) :
    (((J s) ^ m) f).val = ((s ^ m : ℚ) : K) •
      orderedAverages (K := K) (action phi (lift phi n)) U m
        (transport (action phi (lift phi n) ^ m) ((sourceUnit phi L n Ξ).val ^ m) f.val) := by
  rw [averaged_pow_value]
  exact LinearMap.congr_fun
    (RadicalAverageIterateR14.rational_average_transport_pow s
      (action phi (lift phi n)) (sourceUnit phi L n Ξ).val U m) f.val

theorem averaged_source_period (s : ℚ) (r : ℕ)
    (horder : orderOf phi = r) (hfix : phi n = n) (hpow : n ^ r ∈ L) (f : CP) :
    (((J s) ^ r) f).val = ((s ^ r : ℚ) : K) •
      orderedAverages (K := K) (action phi (lift phi n)) U r ((RP (n ^ r) f).val) := by
  rw [averaged_pow_ordered, ← CoefficientTransportPowerR14.transport_pow]
  change ((s ^ r : ℚ) : K) •
    orderedAverages (K := K) (action phi (lift phi n)) U r ((raw phi L n Ξ ^ r) f.val) = _
  rw [CyclicLiftSourceTransportR14.raw_power phi L n Ξ P hLP ρ ρP hext
    (fun l => inflate_levi P L U hLP hUP hdis hfactor ρ l) r horder hfix hpow f]

end Feit.CyclicLiftCarrierPowerR14
