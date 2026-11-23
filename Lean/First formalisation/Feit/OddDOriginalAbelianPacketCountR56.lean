import Feit.OddDOriginalMultiplicityFreeR56
import Feit.OrdinaryCyclicPacketSumR6
import Feit.OrdinaryAbelianQuotientTwistSumR12
import Feit.OrdinaryFiniteCharacterExpansionR6

/-! The actual noncyclic restriction/selftwist count for the SAME original
rho and N. Original projector incidence already derives multiplicity one.
The literal integral expansion yields its restriction norm; the retained
finite-abelian quotient twist sum and irreducible orthogonality identify
that norm with actual quotient-linear selftwists. No cyclicity,
multiplicity-free result, supplied packet cardinality or unrelated W/R is
an input. The R12 theorem derives enough roots of unity over C internally.
Actual finite quotient commutativity and original geometry/Clifford/Taylor
data are explicit. Component-twist identification, numeric four, and the
actual orbit-to-packet bijection remain separate applications. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators commutatorElement
namespace Feit.OddDOriginalAbelianPacketCountR56
open IsotypicStabilizerTraceR2 OddDOriginalEnrichedIndicesR55
open OddDOriginalLiteralIncidenceR55

variable {G Pair C Z0 : Type} [Group G] [Finite G] [Finite Pair] [Group C] [Group Z0] {s : ℕ}
  (N : Subgroup G) [N.Normal] (rho : Irr G)
  (U B : Pair → Subgroup N) (theta : ∀ p, Irr (U p))
  (j : ∀ p, B p →* stabilizer (U p) (theta p))
  (p0 : Pair) (F : C →* C)
  (phi : F.eqLocus (MonoidHom.id C) →* G) (hphi : Function.Injective phi)
  (a : F.eqLocus (MonoidHom.id C) →* MulAut (U p0))
  (hlabel : ∀ h u, theta p0 (a h u) = theta p0 u)
  (hconj : ∀ h (u : U p0),
    phi h * ((u : N) : G) * (phi h)⁻¹ = (((a h u : U p0) : N) : G))
  [Nontrivial (space (rho.realization.representation.comp N.subtype) (U p0) (theta p0))]

variable (Z : Subgroup C) (hZ : Z ≤ Subgroup.center C)
  (z0 : C) (hz0 : z0 ∈ Z) (hz02 : z0 * z0 = 1)
  (volume : (Fin (2 * s) → ZMod 2) → C)
  (delta : Fin (2 * s) → ZMod 2)
  (hdeltaEven : (∑ i, delta i) = 0)
  (hdelta : ¬ ∀ i j, delta i = delta j)
  (hF : ∀ v, (∑ i, v i) = 0 →
    F (volume v) = z0 ^ (OddDOriginalRationalSwapR54.dot delta v).val * volume v)
  (hcommVolume : ∀ v w, (∑ i, v i) = 0 → (∑ i, w i) = 0 →
    ⁅volume v, volume w⁆ = z0 ^ (OddDOriginalRationalSwapR54.dot v w).val)
  (hLang : ∀ a ∈ Z, ∃ z ∈ Z, z⁻¹ * F z = a)
  (B0 : Subgroup (F.eqLocus (MonoidHom.id C))) [B0.Normal] [Finite B0]
  (z : Z0 →* Subgroup.center B0) (lambda : Z0 →* ℂˣ)
  (hscalar : ∀ c : Z0, ((OddDOriginalLiteralMultiplicityR55.originalAction N rho (U p0) (theta p0) phi a hlabel hconj).comp B0.subtype) (z c : B0) =
    (lambda c : ℂ) • (1 : Module.End ℂ (space (rho.realization.representation.comp N.subtype) (U p0) (theta p0))))
  (hcomm : ∀ u v : B0, ⁅u, v⁆ ∈ Subgroup.center B0)
  (hpair : ∀ u : B0, u ∉ Subgroup.center B0 →
    ∃ v : B0, ∃ c : Z0, (z c : B0) = ⁅u, v⁆ ∧ lambda c ≠ 1)
  (d : ℕ) (hindex : (Subgroup.center B0).index = d ^ 2)
  (c0 : Z0) (hnegative : (lambda c0 : ℂ) = -1)
  (h : Subgroup.center B0)
  (hbase : (((z c0 : B0) : (F.eqLocus (MonoidHom.id C))) : C) = z0)
  (hvolume : (((h : B0) : (F.eqLocus (MonoidHom.id C))) : C) = volume delta)


variable
  (htotal : Module.finrank ℂ (space
    (rho.realization.representation.comp N.subtype) (U p0) (theta p0)) = 2 * d)
  (himage : B0.map phi = (B p0).map N.subtype)
  (hJbase : ∀ b : B p0, inclusion (U p0) (theta p0) (j p0 b) = (b : N))
  [MulAction G Pair]
  (eU : ∀ (g : G) (p : Pair), U p ≃* U (g • p))
  (eB : ∀ (g : G) (p : Pair), B p ≃* B (g • p))
  (hU : ∀ g p (u : U p), (eU g p u : N) = (MulAut.conjNormal g) (u : N))
  (hJ : ∀ g p (b : B p), inclusion (U (g • p)) (theta (g • p))
    (j (g • p) (eB g p b)) =
      (MulAut.conjNormal g) (inclusion (U p) (theta p) (j p b)))
  (htheta : ∀ g p (u : U p), theta (g • p) (eU g p u) = theta p u)
  (hB : ∀ g p (b : B p), (eB g p b : N) = (MulAut.conjNormal g) (b : N))
  (hfix : ∀ h : F.eqLocus (MonoidHom.id C), phi h • p0 = p0)
  (hbaseOrbit : ∀ p : Pair, ∃ g : G, g • p0 = p)

include hphi hlabel hconj hZ hz0 hz02 hdeltaEven hdelta hF hcommVolume hLang
  hscalar hcomm hpair hindex hnegative hbase hvolume htotal himage hJbase
  hU hJ htheta hB hfix hbaseOrbit in
/-- Literal value expansion, with coefficient one derived for the original
projectors. The retained cyclic proof is reused only as a finite-sum pattern;
its cyclic multiplicity theorem is replaced by the actual original proof. -/
theorem original_restriction_value (n : N) : rho n = ∑ chi : OrdinaryCyclicPacketSumR6.Packet N rho, chi.val n := by
  classical
  let : Fintype (Irr N) := Fintype.ofFinite _
  let v := OrdinaryVirtualExpansionR2.character (rho.realization.representation.comp N.subtype)
  have hc (chi : Irr N) : (v chi : ℂ) =
      if Irr.LiesAbove N.subtype chi rho then 1 else 0 := by
    have hcoeff := OrdinaryVirtualExpansionR2.coefficient_pairing
      (rho.realization.representation.comp N.subtype) chi
    change (v chi : ℂ) = characterInnerProduct (chi : N → ℂ)
      (rho.realization.character ∘ N.subtype) at hcoeff
    rw [Irr.realization_character] at hcoeff
    rw [hcoeff]
    by_cases ha : Irr.LiesAbove N.subtype chi rho
    · rw [if_pos ha]
      exact OddDOriginalMultiplicityFreeR56.original_pairing_eq_one
        N rho U B theta j p0 F phi hphi a hlabel hconj
        Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
        B0 z lambda hscalar hcomm hpair d hindex c0 hnegative h hbase hvolume htotal
        himage hJbase eU eB hU hJ htheta hB hfix hbaseOrbit chi ha
    · rw [if_neg ha]
      exact not_ne_iff.mp ha
  have hv : VirtualCharacter.character v n = rho n := by
    have h := congrFun (OrdinaryVirtualExpansionR2.character_values
      (rho.realization.representation.comp N.subtype)) n
    exact h.trans (congrFun rho.realization_character n)
  rw [← hv]
  change v.sum (fun chi z => (z : ℂ) * chi n) = _
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp_rw [hc]
  have hs := Finset.sum_subtype
    (p := fun chi : Irr N => Irr.LiesAbove N.subtype chi rho)
    (F := (inferInstance : Fintype (OrdinaryCyclicPacketSumR6.Packet N rho)))
    (Finset.univ.filter (fun chi : Irr N => Irr.LiesAbove N.subtype chi rho))
    (fun chi => by simp) (fun chi => chi n)
  simpa only [Finset.sum_filter, ite_mul, one_mul, zero_mul] using hs

include hphi hlabel hconj hZ hz0 hz02 hdeltaEven hdelta hF hcommVolume hLang
  hscalar hcomm hpair hindex hnegative hbase hvolume htotal himage hJbase
  hU hJ htheta hB hfix hbaseOrbit in
/-- The SAME restriction norm counts the actual distinct constituents. -/
theorem original_restriction_norm :
    characterInnerProduct ((rho : G → ℂ) ∘ N.subtype)
      ((rho : G → ℂ) ∘ N.subtype) =
      (Nat.card (OrdinaryCyclicPacketSumR6.Packet N rho) : ℂ) := by
  classical
  have hres : (rho : G → ℂ) ∘ N.subtype =
      fun n => ∑ chi : OrdinaryCyclicPacketSumR6.Packet N rho, chi.val n := by
    funext n
    exact original_restriction_value
      N rho U B theta j p0 F phi hphi a hlabel hconj
        Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
        B0 z lambda hscalar hcomm hpair d hindex c0 hnegative h hbase hvolume htotal
        himage hJbase eU eB hU hJ htheta hB hfix hbaseOrbit n
  calc
    _ = characterInnerProduct
        (fun n => ∑ chi : OrdinaryCyclicPacketSumR6.Packet N rho, chi.val n)
        ((rho : G → ℂ) ∘ N.subtype) :=
      congrArg (fun f : N → ℂ => characterInnerProduct f
        ((rho : G → ℂ) ∘ N.subtype)) hres
    _ = ∑ chi : OrdinaryCyclicPacketSumR6.Packet N rho,
        characterInnerProduct (chi.val : N → ℂ) ((rho : G → ℂ) ∘ N.subtype) := by
      unfold characterInnerProduct
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      have hc (chi : OrdinaryCyclicPacketSumR6.Packet N rho) :
          characterInnerProduct (chi.val : N → ℂ) ((rho : G → ℂ) ∘ N.subtype) = 1 :=
        OddDOriginalMultiplicityFreeR56.original_pairing_eq_one
          N rho U B theta j p0 F phi hphi a hlabel hconj
          Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
          B0 z lambda hscalar hcomm hpair d hindex c0 hnegative h hbase hvolume htotal
          himage hJbase eU eB hU hJ htheta hB hfix hbaseOrbit chi.val chi.property
      simp_rw [hc]
      simp [Nat.card_eq_fintype_card]

include hphi hlabel hconj hZ hz0 hz02 hdeltaEven hdelta hF hcommVolume hLang
  hscalar hcomm hpair hindex hnegative hbase hvolume htotal himage hJbase
  hU hJ htheta hB hfix hbaseOrbit in
/-- The exact original packet/selftwist equality for a finite abelian
quotient. In particular no cyclic restriction theorem is used. -/
theorem original_packet_card_eq_selftwists [IsMulCommutative (G ⧸ N)] :
    Nat.card (OrdinaryCyclicPacketSumR6.Packet N rho) =
      Nat.card {ell : G ⧸ N →* ℂˣ //
        rho.twist (ell.comp (QuotientGroup.mk' N)) = rho} := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype (G ⧸ N →* ℂˣ) := Fintype.ofFinite _
  apply Nat.cast_injective (R := ℂ)
  rw [← original_restriction_norm
    N rho U B theta j p0 F phi hphi a hlabel hconj
        Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
        B0 z lambda hscalar hcomm hpair d hindex c0 hnegative h hbase hvolume htotal
        himage hJbase eU eB hU hJ htheta hB hfix hbaseOrbit]
  rw [← OrdinaryAbelianQuotientTwistSumR12.sum_quotient_twist_pairing N]
  have hv (ell : G ⧸ N →* ℂˣ) :
      (fun g => (ell (QuotientGroup.mk' N g) : ℂ) * rho g) =
        (rho.twist (ell.comp (QuotientGroup.mk' N)) : G → ℂ) := by
    funext g
    simp only [Irr.twist_apply, MonoidHom.comp_apply, mul_comm]
  simp_rw [hv, OrdinaryFiniteCharacterExpansionR6.irreducible_pairing]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  norm_cast
  simp [eq_comm]

end Feit.OddDOriginalAbelianPacketCountR56
