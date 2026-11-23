import Feit.OddDOriginalCentralOrbitR54
import Feit.CentralCharacter

/-! Original case-B enriched-character stabilizer, odd_d_equal_cusps.tex334-341.
The SAME volume coordinates and commutator determine the conjugation of
h=e_delta. Actual enriched-action covariance fixes eta. Its nontrivial
central value at z0 and the nonzero central trace at h force the sign zero.
The actual boundary then gives trivial stabilizer image and the retained
index/central-action APIs count four N-orbits in this SAME enriched G-orbit.

Actual enriched-action/character covariance, Clifford volume/embedding and
quotient dictionaries remain INTERNAL. The character is the actual chosen
occurring constituent, not a new universal Heisenberg input. Exhaustion of
all enriched pairs and the case-A/C attachments remain separate. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators commutatorElement
namespace Feit.OddDOriginalEnrichedCaseBOrbitR54
open OddDOriginalRationalSwapR54 KernelOrbitStabilizerQuotientR3

variable {C G D X : Type*} [Group C] [Group G] [Group D] [MulAction G X]
  {s : ℕ} (F : C →* C) (Z : Subgroup C) (hZ : Z ≤ Subgroup.center C)
  (K : Subgroup C) (z0 : C)
  (volume : (Fin (2 * s) → ZMod 2) → C)
  (delta : Fin (2 * s) → ZMod 2)
  (hdeltaEven : (∑ j, delta j) = 0)
  (hF : ∀ v, (∑ j, v j) = 0 →
    F (volume v) = z0 ^ (dot delta v).val * volume v)
  (hcomm : ∀ v w, (∑ j, v j) = 0 → (∑ j, w j) = 0 →
    ⁅volume v, volume w⁆ = z0 ^ (dot v w).val)
  (i : G →* C) (hi : Function.Injective i)
  (q : G →* D) (x : X)
  (hcoord : ∀ g ∈ MulAction.stabilizer G x,
    ∃ v : Fin (2 * s) → ZMod 2, (∑ j, v j) = 0 ∧
      ∃ z ∈ Z, i g = volume v * z)
  (obstruction : K →* D)
  (hboundary : ∀ g (v : Fin (2 * s) → ZMod 2), (∑ j, v j) = 0 →
    ∀ z ∈ Z, i g = volume v * z → ∀ a : K,
      (a : C) = F (volume v) * (volume v)⁻¹ → q g = obstruction a)
  (B : Subgroup G) [Finite B] (eta : OrdinaryIrreducibleCharacter B)
  (c0 h : Subgroup.center B) (hfaith : eta.centralCharacter c0 ≠ 1)
  (hbase : i ((c0 : B) : G) = z0)
  (hvolume : i ((h : B) : G) = volume delta)
  (hcov : ∀ g ∈ MulAction.stabilizer G x, ∀ b : B,
    ∃ b' : B, (b' : G) = g * (b : G) * g⁻¹ ∧
      eta.character b' = eta.character b)

include hZ hdeltaEven hcomm hi hfaith hbase hvolume hcov in
/-- The actual enriched stabilizer cannot carry the nonzero volume sign.
Only its actual conjugation of the SAME central h is used. -/
theorem original_stabilizer_sign (g : G) (hg : g ∈ MulAction.stabilizer G x)
    (v : Fin (2 * s) → ZMod 2) (hv : (∑ j, v j) = 0)
    (z : C) (hz : z ∈ Z) (hgcoord : i g = volume v * z) :
    dot delta v = 0 := by
  by_contra hn
  have hd : dot delta v = 1 :=
    (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hn
  have hd' : dot v delta = 1 := by simpa only [dot, mul_comm] using hd
  have hc : volume v * volume delta * (volume v)⁻¹ = z0 * volume delta := by
    have he := congrArg (fun a : C => a * volume delta) (hcomm v delta hv hdeltaEven)
    simpa [commutatorElement_def, hd', ZMod.val_one_eq_one_mod, mul_assoc] using he
  have hzcomm : Commute z (volume delta) :=
    (Subgroup.mem_center_iff.mp (hZ hz) (volume delta)).symm
  have hconj : (volume v * z) * volume delta * (volume v * z)⁻¹ =
      z0 * volume delta := by
    calc
      (volume v * z) * volume delta * (volume v * z)⁻¹ =
          volume v * (z * volume delta * z⁻¹) * (volume v)⁻¹ := by
            simp only [mul_inv_rev, mul_assoc]
      _ = volume v * volume delta * (volume v)⁻¹ := by
        rw [hzcomm.eq]
        simp only [mul_assoc, mul_inv_cancel, mul_one]
      _ = z0 * volume delta := hc
  obtain ⟨b, hb, htrace⟩ := hcov g hg (h : B)
  have hb' : b = (c0 : B) * (h : B) := by
    apply Subtype.ext
    apply hi
    change i (b : G) = i (((c0 : B) : G) * ((h : B) : G))
    rw [hb]
    simpa only [map_mul, map_inv, hgcoord, hvolume, hbase] using hconj
  have hvalues : eta.character ((c0 : B) * (h : B)) =
      (eta.centralCharacter c0 : ℂ) * eta.character (h : B) := by
    change eta.character ((c0 * h : Subgroup.center B) : B) = _
    rw [eta.character_center, eta.character_center, map_mul, Units.val_mul]
    ring
  have hnonzero : eta.character (h : B) ≠ 0 := by
    rw [eta.character_center]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr eta.degree_pos.ne')
      (eta.centralCharacter h).ne_zero
  rw [hb', hvalues] at htrace
  have he : (eta.centralCharacter c0 : ℂ) = 1 :=
    mul_right_cancel₀ hnonzero (htrace.trans (one_mul _).symm)
  exact hfaith (Units.ext he)

include hZ hdeltaEven hF hcomm hi hcoord hboundary hfaith hbase hvolume hcov in
/-- The actual boundary of every enriched stabilizer element is one.
No stabilizer image or character-orbit count is supplied. -/
theorem original_enriched_image : stabilizerImage q x = ⊥ := by
  apply bot_unique
  rintro a ⟨g, rfl⟩
  change q (g : G) = 1
  obtain ⟨v, hv, z, hz, hg⟩ := hcoord g g.property
  have hd := original_stabilizer_sign Z hZ z0 volume delta hdeltaEven hcomm
    i hi x B eta c0 h hfaith hbase hvolume hcov g g.property v hv z hz hg
  have he : ((1 : K) : C) = F (volume v) * (volume v)⁻¹ := by
    rw [hF v hv, hd]
    simp
  exact (hboundary g v hv z hz hg 1 he).trans (map_one obstruction)

include hZ hdeltaEven hF hcomm hi hcoord hboundary hfaith hbase hvolume hcov in
/-- Four N-orbits in the SAME enriched G-orbit. Central rational scalars
are removed by the existing same-action relation, not an assumed count. -/
theorem original_enriched_count (N T : Subgroup G) [N.Normal]
    (hker : q.ker = N ⊔ T) (hT : T ≤ Subgroup.center G)
    (hfix : ∀ t ∈ T, t • x = x)
    (hq : Function.Surjective q) (hD : Nat.card D = 4) :
    Nat.card (MulAction.orbitRel.Quotient N (MulAction.orbit G x)) = 4 := by
  have himage := original_enriched_image F Z hZ K z0 volume delta hdeltaEven
    hF hcomm i hi q x hcoord obstruction hboundary B eta c0 h hfaith hbase hvolume hcov
  have hc : Nat.card (MulAction.orbitRel.Quotient q.ker (MulAction.orbit G x)) = 4 := by
    rw [card_kernelOrbits_eq_index q x hq, himage]
    simpa using hD
  let e : MulAction.orbitRel.Quotient N (MulAction.orbit G x) ≃
      MulAction.orbitRel.Quotient q.ker (MulAction.orbit G x) :=
    Quotient.congrRight
      (OddDOriginalCentralOrbitR54.original_orbit_rel q x N T hker hT hfix)
  exact (Nat.card_congr e).trans hc

end Feit.OddDOriginalEnrichedCaseBOrbitR54
