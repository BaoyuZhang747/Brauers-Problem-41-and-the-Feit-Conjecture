import Feit.CyclicLiftCorrectedCarrierR14
import Feit.RadicalAverageTransportR14
import Mathlib.Algebra.Group.Commute.Defs

/-! The literal theta-word form of the original corrected operator power.
Field stability of U and n derives commutation with the same source transport.
The normalization c can be specialized to z^length(u); it is not sqrt(card U).
No normalized gallery composition or period is assumed. -/
noncomputable section
namespace Feit.CyclicLiftThetaPowerR14
open ParabolicLeviProjectionR13 (inflate)
open CarterThetaCoefficientReturnR14 (rationalTheta)
open RadicalSemilinearReturnR13 (transport)
open CyclicLiftSourceTransportR14 (action sourceUnit)
open CyclicLiftGeometryR14 (lift)

variable {K S V : Type*} [Field K] [CharZero K] [Group S] [Fintype S]
  [AddCommGroup V] [Module K V]

theorem rationalTheta_transport_commute (phi : MulAut S) (T : Module.End K V)
    (U : Subgroup S) (n : S) (c : ℚ)
    (hU : U.map phi.toMonoidHom = U) (hn : phi n = n) :
    Commute (rationalTheta (K := K) U n c) (transport phi T) := by
  have h := RadicalAverageTransportR14.transport_rationalTheta phi T U n c
  rw [hU, hn] at h
  exact h.symm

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
local notation "CP" => Representation.coindV P.subtype ρP
local notation "D" => CyclicLiftCorrectedCarrierR14.corrected L P U Q W hLP hUP hdis
  hfactor hLQ hWQ hdis' hfactor' ρ phi n hL hn Ξ hext hPQ hUW

theorem corrected_pow_theta (c : ℚ) (hU : U.map phi.toMonoidHom = U)
    (hfix : phi n = n) (m : ℕ) (f : CP) :
    ((D c ^ m) f).val = (rationalTheta (K := K) U n c ^ m)
      (transport (phi ^ m) ((sourceUnit phi L n Ξ).val ^ m) f.val) := by
  have h : ((rationalTheta (K := K) U n c).comp
      (transport phi (sourceUnit phi L n Ξ).val)).comp
        (Representation.coindV P.subtype ρP).subtype =
      (Representation.coindV P.subtype ρP).subtype.comp (D c) := by
    apply LinearMap.ext
    intro g
    exact (CyclicLiftCorrectedCarrierR14.corrected_value L P U Q W hLP hUP hdis
      hfactor hLQ hWQ hdis' hfactor' ρ phi n hL hn Ξ hext hPQ hUW c g).symm
  have hp := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute h m) f
  change (((rationalTheta (K := K) U n c *
    transport phi (sourceUnit phi L n Ξ).val : Module.End K (S → V)) ^ m) f.val) = ((D c ^ m) f).val at hp
  rw [(rationalTheta_transport_commute phi (sourceUnit phi L n Ξ).val U n c hU hfix).mul_pow,
    CoefficientTransportPowerR14.transport_pow] at hp
  exact hp.symm

theorem corrected_source_period_theta (c : ℚ) (hU : U.map phi.toMonoidHom = U)
    (r : ℕ) (horder : orderOf phi = r) (hfix : phi n = n) (hpow : n ^ r ∈ L) (f : CP) :
    ((D c ^ r) f).val = fun x => ρ ⟨n ^ r, hpow⟩
      ((rationalTheta (K := K) U n c ^ r) f.val x) := by
  have h := corrected_pow_theta L P U Q W hLP hUP hdis hfactor hLQ hWQ hdis' hfactor'
    ρ phi n hL hn Ξ hext hPQ hUW c hU hfix r f
  have hp : phi ^ r = 1 := by simpa only [horder] using pow_orderOf_eq_one phi
  rw [hp, CyclicLiftSourceTransportR14.source_power phi L n Ξ ρ hext r horder hfix hpow] at h
  have hU1 : U.map (1 : MulAut S).toMonoidHom = U := by
    change U.map (MonoidHom.id S) = U
    exact Subgroup.map_id U
  have hc := rationalTheta_transport_commute (1 : MulAut S) (ρ ⟨n ^ r, hpow⟩)
    U n c hU1 rfl
  exact h.trans (LinearMap.congr_fun (hc.pow_left r).eq f.val)

end Feit.CyclicLiftThetaPowerR14
