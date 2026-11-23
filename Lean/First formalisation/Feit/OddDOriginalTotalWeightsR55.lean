import Feit.OddDOriginalLiteralMultiplicityR55
import Feit.OddDOriginalEnrichedOrbitR55
import Feit.OddDOriginalProjectedTransportR55

/-! The SAME rho restricted to N supplies the total projector trace.
Actual group conjugation and character invariance derive its transport.
The original centralizer/Lang/Clifford/Taylor fibre and geometric base orbit
then give weight one at every enriched index. No total-weight, projected
covariance or enriched-transitivity outcome is supplied. Actual subgroup,
fibre-coordinate and geometric population remain INTERNAL. -/
noncomputable section
open scoped Classical BigOperators commutatorElement
set_option Elab.async false
namespace Feit.OddDOriginalTotalWeightsR55
open IsotypicStabilizerTraceR2

section Transport
variable {G D D' : Type} [Group G] [Finite G] [Group D] [Finite D]
  [Group D'] [Finite D'] (N : Subgroup G) [N.Normal] (rho : Irr G)
  (U U' : Subgroup N) (theta : Irr U) (theta' : Irr U')
  (g : G) (eU : U ≃* U') (eD : D ≃* D')
  (j : D →* stabilizer U theta) (j' : D' →* stabilizer U' theta')
  (hU : ∀ u : U, (eU u : N) = (MulAut.conjNormal g) (u : N))
  (hJ : ∀ d : D, inclusion U' theta' (j' (eD d)) =
    (MulAut.conjNormal g) (inclusion U theta (j d)))
  (htheta : ∀ u : U, theta' (eU u) = theta u)

local instance (V : Subgroup N) : Fintype V := Fintype.ofFinite V

include hU hJ htheta in
/-- Reindex the literal rho|N projector, deriving its trace covariance
from rho's actual conjugacy invariance, with no irreducibility of rho|N. -/
theorem total_character_transport (d : D) :
    Representation.character
      ((representation (rho.realization.representation.comp N.subtype) U' theta').comp j') (eD d) =
    Representation.character
      ((representation (rho.realization.representation.comp N.subtype) U theta).comp j) d := by
  change (representation (rho.realization.representation.comp N.subtype) U' theta').character
      (j' (eD d)) =
    (representation (rho.realization.representation.comp N.subtype) U theta).character (j d)
  have hreal : Representation.character (rho.realization.representation.comp N.subtype) =
      (fun n : N => rho (n : G)) := by
    funext n
    change rho.realization.character (n : G) = rho (n : G)
    exact congrFun rho.realization_character (n : G)
  rw [character_formula, character_formula]
  simp only [hreal]
  have ht1 : theta' 1 = theta 1 := by simpa only [map_one] using htheta 1
  have hcard : Nat.card U = Nat.card U' := Nat.card_congr eU.toEquiv
  rw [ht1, ← hcard]
  have hc (n : N) : rho ((MulAut.conjNormal g n : N) : G) = rho (n : G) := by
    change rho (g * (n : G) * g⁻¹) = rho (n : G)
    exact rho.apply_conj (n : G) g
  congr 1
  symm
  apply Fintype.sum_equiv eU.toEquiv
  intro u
  change theta u⁻¹ * rho ((inclusion U theta (j d) * (u : N) : N) : G) =
    theta' (eU u)⁻¹ *
      rho ((inclusion U' theta' (j' (eD d)) * (eU u : N) : N) : G)
  rw [← map_inv, htheta, hU, hJ, ← map_mul, hc]

include hU hJ htheta in
/-- Transport the SAME enriched character's total projector multiplicity.
Both pairing arguments are reindexed by the actual subgroup equivalence. -/
theorem total_pairing_transport (eta : Irr D) (eta' : Irr D')
    (heta : ∀ d : D, eta' (eD d) = eta d) :
    characterInnerProduct (eta' : D' → ℂ)
      (Representation.character
        ((representation (rho.realization.representation.comp N.subtype) U' theta').comp j')) =
    characterInnerProduct (eta : D → ℂ)
      (Representation.character
        ((representation (rho.realization.representation.comp N.subtype) U theta).comp j)) := by
  have he : (fun d : D => eta' (eD d)) = (eta : D → ℂ) := funext heta
  have ht : (fun d : D => Representation.character
      ((representation (rho.realization.representation.comp N.subtype) U' theta').comp j') (eD d)) =
      Representation.character
        ((representation (rho.realization.representation.comp N.subtype) U theta).comp j) := by
    funext d
    exact total_character_transport N rho U U' theta theta' g eU eD j j' hU hJ htheta d
  have hp := VirtualFiberProduct.pairing_comp_equiv eD (eta' : D' → ℂ)
    (Representation.character
      ((representation (rho.realization.representation.comp N.subtype) U' theta').comp j'))
  rw [he, ht] at hp
  exact hp.symm
end Transport

section Original
variable {G : Type} [Group G] [Finite G]
variable {C Z0 : Type} [Group C] [Group Z0] {s : ℕ}
  (F : C →* C)
  (N : Subgroup G) [N.Normal] (rho : Irr G) (U0 : Subgroup N) (theta0 : Irr U0)
  (phi : F.eqLocus (MonoidHom.id C) →* G)
  (act : F.eqLocus (MonoidHom.id C) →* MulAut U0)
  (hfixTheta : ∀ h u, theta0 (act h u) = theta0 u)
  (hconj : ∀ h (u : U0),
    phi h * ((u : N) : G) * (phi h)⁻¹ = (((act h u : U0) : N) : G))
  [Nontrivial (IsotypicStabilizerTraceR2.space
    (rho.realization.representation.comp N.subtype) U0 theta0)]

variable (Z : Subgroup C) (hZ : Z ≤ Subgroup.center C)
  (z0 : C) (hz0 : z0 ∈ Z) (hz02 : z0 * z0 = 1)
  (volume : (Fin (2 * s) → ZMod 2) → C)
  (delta : Fin (2 * s) → ZMod 2)
  (hdeltaEven : (∑ i, delta i) = 0)
  (hdelta : ¬ ∀ i j0, delta i = delta j0)
  (hF : ∀ v, (∑ i, v i) = 0 →
    F (volume v) = z0 ^ (OddDOriginalRationalSwapR54.dot delta v).val * volume v)
  (hcommVolume : ∀ v w, (∑ i, v i) = 0 → (∑ i, w i) = 0 →
    ⁅volume v, volume w⁆ = z0 ^ (OddDOriginalRationalSwapR54.dot v w).val)
  (hLang : ∀ c ∈ Z, ∃ t ∈ Z, t⁻¹ * F t = c)
  (D : Subgroup (F.eqLocus (MonoidHom.id C))) [D.Normal] [Finite D]
  (j0 : D →* IsotypicStabilizerTraceR2.stabilizer U0 theta0)
  (hD : ∀ b : D, phi (b : F.eqLocus (MonoidHom.id C)) =
    ((IsotypicStabilizerTraceR2.inclusion U0 theta0 (j0 b) : N) : G))
  (z : Z0 →* Subgroup.center D) (lambda : Z0 →* ℂˣ)
  (hscalar : ∀ c : Z0,
    ((OddDOriginalLiteralMultiplicityR55.originalAction N rho U0 theta0 phi act hfixTheta hconj).comp D.subtype) (z c : D) =
      (lambda c : ℂ) • (1 : Module.End ℂ
        (IsotypicStabilizerTraceR2.space
          (rho.realization.representation.comp N.subtype) U0 theta0)))
  (hcomm : ∀ u v : D, ⁅u, v⁆ ∈ Subgroup.center D)
  (hpair : ∀ u : D, u ∉ Subgroup.center D →
    ∃ v : D, ∃ c : Z0, (z c : D) = ⁅u, v⁆ ∧ lambda c ≠ 1)
  (d : ℕ) (hindex : (Subgroup.center D).index = d ^ 2)
  (c0 : Z0) (hnegative : (lambda c0 : ℂ) = -1)
  (h : Subgroup.center D)
  (hbase : (((z c0 : D) : F.eqLocus (MonoidHom.id C)) : C) = z0)
  (hvolume : (((h : D) : F.eqLocus (MonoidHom.id C)) : C) = volume delta)
  (htotal : Module.finrank ℂ (IsotypicStabilizerTraceR2.space
    (rho.realization.representation.comp N.subtype) U0 theta0) = 2 * d)


include hZ hz0 hz02 hdeltaEven hdelta hF hcommVolume hLang hD
  hscalar hcomm hpair hindex hnegative hbase hvolume htotal in
/-- The original literal fibre supplies every occurring base weight, and
the derived enriched orbit plus actual trace transport supplies all indices.
No universal weight-one or enriched-transitivity hypothesis is used. -/
theorem original_total_weights
    {Pair E : Type} [MulAction G Pair] [MulAction G E]
    (base : E → Pair) (hbaseAction : ∀ g e, base (g • e) = g • base e)
    (p0 : Pair) (hbaseOrbit : ∀ p : Pair, ∃ g : G, g • p0 = p)
    (coordinates : {e : E // base e = p0} ≃
      {xi : Irr D // characterInnerProduct (xi : D → ℂ)
        (Representation.character
          ((OddDOriginalLiteralMultiplicityR55.originalAction
            N rho U0 theta0 phi act hfixTheta hconj).comp D.subtype)) ≠ 0})
    (hfix : ∀ c : F.eqLocus (MonoidHom.id C), phi c • p0 = p0)
    (htransport : ∀ (c : F.eqLocus (MonoidHom.id C))
      (x : {e : E // base e = p0}) (b : D),
      (coordinates ⟨phi c • x.val,
        (hbaseAction (phi c) x.val).trans (by rw [x.property]; exact hfix c)⟩).val b =
      (coordinates x).val ((MulAut.conjNormal c⁻¹) b))
    (B : E → Type) [∀ e, Group (B e)] [∀ e, Finite (B e)]
    (U : E → Subgroup N) (theta : ∀ e, Irr (U e))
    (j : ∀ e, B e →* stabilizer (U e) (theta e)) (eta : ∀ e, Irr (B e))
    (eU : ∀ (g : G) (e : E), U e ≃* U (g • e))
    (eB : ∀ (g : G) (e : E), B e ≃* B (g • e))
    (hU : ∀ g e (u : U e), (eU g e u : N) = (MulAut.conjNormal g) (u : N))
    (hJ : ∀ g e (b : B e), inclusion (U (g • e)) (theta (g • e))
      (j (g • e) (eB g e b)) = (MulAut.conjNormal g) (inclusion (U e) (theta e) (j e b)))
    (htheta : ∀ g e (u : U e), theta (g • e) (eU g e u) = theta e u)
    (heta : ∀ g e (b : B e), eta (g • e) (eB g e b) = eta e b)
    (qU : ∀ x : {e : E // base e = p0}, U0 ≃* U x.val)
    (qB : ∀ x : {e : E // base e = p0}, D ≃* B x.val)
    (hqU : ∀ x (u : U0), (qU x u : N) = (u : N))
    (hqJ : ∀ x (b : D), inclusion (U x.val) (theta x.val) (j x.val (qB x b)) =
      inclusion U0 theta0 (j0 b))
    (hqtheta : ∀ x (u : U0), theta x.val (qU x u) = theta0 u)
    (hqeta : ∀ x (b : D), eta x.val (qB x b) = (coordinates x).val b) :
    ∀ e : E, characterInnerProduct (eta e : B e → ℂ)
      (Representation.character
        ((representation (rho.realization.representation.comp N.subtype) (U e) (theta e)).comp
          (j e))) = 1 := by
  classical
  obtain ⟨e0,he0,horbit⟩ :=
    OddDOriginalEnrichedOrbitR55.exists_original_enriched_orbit
      F Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
      D (OddDOriginalLiteralMultiplicityR55.originalAction
        N rho U0 theta0 phi act hfixTheta hconj)
      z lambda hscalar hcomm hpair d hindex c0 hnegative h hbase hvolume htotal
      base hbaseAction p0 hbaseOrbit coordinates phi hfix htransport
  obtain ⟨r,chi,psi,hne,hchi,hpsi,hcensus,hweight,hshift,hfiber⟩ :=
    OddDOriginalOccurringFiberR55.exists_original_occurring_fiber
      F Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
      D (OddDOriginalLiteralMultiplicityR55.originalAction
        N rho U0 theta0 phi act hfixTheta hconj)
      z lambda hscalar hcomm hpair d hindex c0 hnegative h hbase hvolume htotal
  let x0 : {e : E // base e = p0} := ⟨e0,he0⟩
  have hw := hweight (coordinates x0).val (coordinates x0).property
  have hrep := OddDOriginalLiteralMultiplicityR55.originalAction_restrict
    N rho U0 theta0 phi act hfixTheta hconj D j0 hD
  have hweightEq := congrArg
    (fun R => characterInnerProduct ((coordinates x0).val : D → ℂ)
      (Representation.character R)) hrep
  have hw := hweightEq.symm.trans hw
  have ht0 := total_pairing_transport N rho U0 (U e0) theta0 (theta e0)
    (1 : G) (qU x0) (qB x0) j0 (j e0)
    (by intro u; simpa using hqU x0 u)
    (by intro b; simpa using hqJ x0 b)
    (hqtheta x0) (coordinates x0).val (eta e0) (hqeta x0)
  have h0 : characterInnerProduct (eta e0 : B e0 → ℂ)
      (Representation.character
        ((representation (rho.realization.representation.comp N.subtype) (U e0) (theta e0)).comp
          (j e0))) = 1 := ht0.trans hw
  intro e
  obtain ⟨g,hg⟩ := horbit e
  subst e
  exact (total_pairing_transport N rho (U e0) (U (g • e0)) (theta e0) (theta (g • e0))
    g (eU g e0) (eB g e0) (j e0) (j (g • e0))
    (hU g e0) (hJ g e0) (htheta g e0) (eta e0) (eta (g • e0)) (heta g e0)).trans h0

end Original
end Feit.OddDOriginalTotalWeightsR55
