import Feit.CarterCoefficientTransportR15
import Feit.CyclicLiftInflatedSourceR14

/-! Conjugate the actual coefficient-theta operator through the chosen
source extension. Landing and full-group intertwining are derived on the
original target coinduced carrier. The moved coefficient is literal; no
support-line scalar or additional averaged-D conjugation is assumed. -/
noncomputable section
namespace Feit.CyclicLiftCoefficientCarrierR15
open CyclicAutomorphismAmbient (Ambient)
open CyclicLiftGeometryR14 (lift)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (action lowerHom sourceUnit)
open CyclicLiftInflatedSourceR14 (coinducedEquiv)
open ParabolicLeviProjectionR13 (inflate)
open CarterCoefficientIntertwinerR15
open RadicalSemilinearReturnR13 (transport)

variable {K S V : Type*} [Field K] [Group S] [Fintype S]
  [AddCommGroup V] [Module K V]
  (phi : MulAut S) (L : Subgroup S) (n : S)
  (hL : L.map phi.toMonoidHom = L)
  (hn : n ∈ Subgroup.normalizer (L : Set S))
  (Ξ : Representation K (carrier phi L n) V) (ρ : Representation K L V)
  (hext : ∀ l : L, Ξ (lowerHom phi L n l) = ρ l)
  (P U Q W : Subgroup S)
  (hLP : L ≤ P) (hUP : U ≤ P) (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : S) = l * u)
  [hUNormal : (U.subgroupOf P).Normal]
  (hLQ : L ≤ Q) (hWQ : W ≤ Q) (hdis' : L ⊓ W = ⊥)
  (hfactor' : ∀ q : Q, ∃ l : L, ∃ w : W, (q : S) = l * w)
  [(W.subgroupOf Q).Normal]
  (hPQ : P.map (action phi (lift phi n)).toMonoidHom = Q)
  (hUW : ∀ x ∈ U, action phi (lift phi n) x ∈ W)
  (t : S) (ht : t ∈ Subgroup.normalizer (L : Set S)) (T : Module.End K V)
  (hT : ∀ (l : L) (v : V), T (ρ (inverseLeviAction L t ht l) v) = ρ l (T v))

local notation "act" => action phi (lift phi n)
local notation "A" => sourceUnit phi L n Ξ
local notation "ρQ" => inflate Q L W hLQ hWQ hdis' hfactor' ρ
local notation "CQ" => Representation.coindV Q.subtype ρQ
local notation "RQ" => Representation.coind Q.subtype ρQ
local notation "E" => coinducedEquiv phi L n hL hn Ξ ρ hext
  P U Q W hLP hUP hdis hfactor hLQ hWQ hdis' hfactor' hPQ hUW
local notation "F" => coefficientThetaMap P L U hLP hUP hdis hfactor ρ t ht T hT
local notation "M" => Representation.IntertwiningMap.comp
  (Representation.Equiv.toIntertwiningMap E)
  (Representation.IntertwiningMap.comp F
    (Representation.Equiv.toIntertwiningMap (Representation.Equiv.symm E)))

def movedMap : Representation.IntertwiningMap RQ RQ where
  toLinearMap := (M).toLinearMap
  isIntertwining' g := by
    have hg := (M).isIntertwining' ((act).symm g)
    change (M).toLinearMap.comp (RQ ((act) ((act).symm g))) =
      (RQ ((act) ((act).symm g))).comp (M).toLinearMap at hg
    simpa only [MulEquiv.apply_symm_apply] using hg

theorem movedMap_apply (f : CQ) :
    (movedMap phi L n hL hn Ξ ρ hext P U Q W hLP hUP hdis hfactor
      hLQ hWQ hdis' hfactor' hPQ hUW t ht T hT f).val =
      coefficientTheta (U.map (act).toMonoidHom) ((act) t)
        ((A).val * T * (A).inv) f.val := by
  change (transport (act) (A).val * coefficientTheta U t T *
    transport (act)⁻¹ (A).inv) f.val = _
  exact LinearMap.congr_fun
    (CarterCoefficientTransportR15.conjugate_coefficientTheta (act) (A) U t T) f.val

include hL hn hext hLP hUP hdis hfactor hUNormal hPQ hUW ht hT in
theorem movedTheta_mem (f : CQ) :
    coefficientTheta (U.map (act).toMonoidHom) ((act) t)
      ((A).val * T * (A).inv) f.val ∈ Representation.coindV Q.subtype ρQ := by
  rw [← movedMap_apply phi L n hL hn Ξ ρ hext P U Q W hLP hUP hdis hfactor
    hLQ hWQ hdis' hfactor' hPQ hUW t ht T hT f]
  exact (movedMap phi L n hL hn Ξ ρ hext P U Q W hLP hUP hdis hfactor
    hLQ hWQ hdis' hfactor' hPQ hUW t ht T hT f).property

end Feit.CyclicLiftCoefficientCarrierR15
