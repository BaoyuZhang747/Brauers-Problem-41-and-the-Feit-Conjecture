import Feit.OddDOriginalTotalWeightsR55
import Feit.OddDOriginalCaseBProjectedR55

/-! The case-B conclusion on the SAME literal rho|N projector.
Original geometry constructs the multiplicity-free pair and all-index weights.
The actual fibre coordinate equivalence selects both enriched indices from
those derived characters. The retained incidence theorem then identifies each
projected packet character and proves irreducibility. No arbitrary W/R, sum,
weight, chosen enriched index, covariance or irreducibility outcome is supplied.
Actual geometry, fibre coordinates and hcard remain INTERNAL. -/
noncomputable section
open scoped Classical BigOperators commutatorElement
set_option Elab.async false
namespace Feit.OddDOriginalLiteralCaseBR55
open IsotypicStabilizerTraceR2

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
/-- Construct the two actual enriched indices and the packet association
from the original literal projector, preserving its two individual characters. -/
theorem original_case_b_projected_characters
    {Pair E : Type} [MulAction G Pair] [MulAction G E] [Fintype E] [Nonempty E]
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
    (hqeta : ∀ x (b : D), eta x.val (qB x b) = (coordinates x).val b)
    (hcard : Fintype.card E = Fintype.card (OddDOriginalLiteralIncidenceR55.Packet N rho)) :
    ∃ (xi : Fin 2 → Irr D) (x : Fin 2 → {e : E // base e = p0}),
      Function.Injective (fun k => (x k).val) ∧
      (∀ k, (coordinates (x k)).val = xi k) ∧
      (∀ k, (xi k).degree = d) ∧
      Representation.character
        ((representation (rho.realization.representation.comp N.subtype) U0 theta0).comp j0) =
          (fun b => xi 0 b + xi 1 b) ∧
      ∃ f : E ≃ OddDOriginalLiteralIncidenceR55.Packet N rho,
        (∀ e, OddDOriginalLiteralIncidenceR55.incidence N rho B U theta j eta e (f e)) ∧
        (∀ k : Fin 2,
          Representation.character
            ((representation (f (x k).val).down.val.realization.representation U0 theta0).comp j0) =
              (xi k : D → ℂ) ∧
          Representation.IsIrreducible
            ((representation (f (x k).val).down.val.realization.representation U0 theta0).comp j0)) := by
  classical
  have hweights := OddDOriginalTotalWeightsR55.original_total_weights
    F N rho U0 theta0 phi act hfixTheta hconj Z hZ z0 hz0 hz02 volume delta
    hdeltaEven hdelta hF hcommVolume hLang D j0 hD z lambda hscalar hcomm hpair
    d hindex c0 hnegative h hbase hvolume htotal
    base hbaseAction p0 hbaseOrbit coordinates hfix htransport
    B U theta j eta eU eB hU hJ htheta heta qU qB hqU hqJ hqtheta hqeta
  obtain ⟨r,chi,psi,hchi,hpsi,hne,hsum,hone,htwo,hswap⟩ :=
    OddDOriginalLiteralMultiplicityR55.exists_literal_multiplicity_free_pair
      F N rho U0 theta0 phi act hfixTheta hconj Z hZ z0 hz0 hz02 volume delta
      hdeltaEven hdelta hF hcommVolume hLang D j0 hD z lambda hscalar hcomm hpair
      d hindex c0 hnegative h hbase hvolume htotal
  have hrep := OddDOriginalLiteralMultiplicityR55.originalAction_restrict
    N rho U0 theta0 phi act hfixTheta hconj D j0 hD
  have honeOld := (congrArg
    (fun R => characterInnerProduct chi.character (Representation.character R)) hrep).trans hone
  have htwoOld := (congrArg
    (fun R => characterInnerProduct psi.character (Representation.character R)) hrep).trans htwo
  let xi : Fin 2 → Irr D := fun k => if k = 0 then Irr.ofOrdinary chi else Irr.ofOrdinary psi
  have hxi : Function.Injective xi := by
    intro k l hkl
    fin_cases k <;> fin_cases l
    · rfl
    · exact (hne ((Irr.ofOrdinary_eq_iff chi psi).mp hkl)).elim
    · exact (hne ((Irr.ofOrdinary_eq_iff chi psi).mp hkl.symm)).elim
    · rfl
  have hocc (k : Fin 2) : characterInnerProduct (xi k : D → ℂ)
      (Representation.character
        ((OddDOriginalLiteralMultiplicityR55.originalAction
          N rho U0 theta0 phi act hfixTheta hconj).comp D.subtype)) ≠ 0 := by
    fin_cases k
    · change characterInnerProduct chi.character _ ≠ 0
      rw [honeOld]
      exact one_ne_zero
    · change characterInnerProduct psi.character _ ≠ 0
      rw [htwoOld]
      exact one_ne_zero
  let x : Fin 2 → {e : E // base e = p0} := fun k => coordinates.symm ⟨xi k,hocc k⟩
  have hxcoord (k : Fin 2) : (coordinates (x k)).val = xi k :=
    congrArg Subtype.val (coordinates.apply_symm_apply ⟨xi k,hocc k⟩)
  have hidx : Function.Injective (fun k => (x k).val) := by
    intro k l he
    have heq : x k = x l := Subtype.ext he
    apply hxi
    exact (hxcoord k).symm.trans
      ((congrArg (fun y => (coordinates y).val) heq).trans (hxcoord l))
  have hdeg (k : Fin 2) : (xi k).degree = d := by
    fin_cases k
    · change (Irr.ofOrdinary chi).degree = d
      simpa only [Irr.degree_ofOrdinary] using hchi
    · change (Irr.ofOrdinary psi).degree = d
      simpa only [Irr.degree_ofOrdinary] using hpsi
  have hsum' : Representation.character
      ((representation (rho.realization.representation.comp N.subtype) U0 theta0).comp j0) =
        (fun b => xi 0 b + xi 1 b) := hsum
  have hqe (k : Fin 2) (b : D) : eta (x k).val (qB (x k) b) = xi k b :=
    (hqeta (x k) b).trans (congrArg (fun t : Irr D => t b) (hxcoord k))
  obtain ⟨f,hf,hprojected⟩ :=
    OddDOriginalCaseBProjectedR55.original_case_b_projected_irreducible
      N rho B U theta j eta hweights eU eB hU hJ htheta heta hcard
      U0 theta0 j0 xi (fun k => (x k).val) hidx
      (fun k => qU (x k)) (fun k => qB (x k))
      (fun k => hqU (x k)) (fun k => hqJ (x k))
      (fun k => hqtheta (x k)) hqe hsum'
  exact ⟨xi,x,hidx,hxcoord,hdeg,hsum',f,hf,hprojected⟩

end Feit.OddDOriginalLiteralCaseBR55
