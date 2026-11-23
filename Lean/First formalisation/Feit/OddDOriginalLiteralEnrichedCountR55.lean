import Feit.OddDOriginalEnrichedStabilizerR55
import Feit.OddDOriginalEnrichedCaseBOrbitR54

/-! Case-B count for the literal enriched occurring Index of the SAME
rho|N projector. The actual derived action supplies stabilizer trace
covariance, and central elements fixing the geometric base fix the enriched
index. The retained original volume/sign/boundary proof then counts four
N-orbits in this SAME G-orbit. No enriched covariance, central fixation,
stabilizer image or enriched orbit count is an input.

Original geometry, nontrivial central character, volume/commutator and
quotient data remain INTERNAL. Order four is the actual geometric quotient
order. Exhaustion of all Index objects and the final quotient-to-hcard
identification are separate; the possible C2 x C2 case is not treated as cyclic. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators commutatorElement
namespace Feit.OddDOriginalLiteralEnrichedCountR55
open IsotypicStabilizerTraceR2 OddDOriginalEnrichedIndicesR55
  OddDOriginalRationalSwapR54

variable {G Pair : Type} [Group G] [Finite G]
  (N : Subgroup G) [N.Normal] (rho : Irr G)
  (U B : Pair → Subgroup N) (theta : ∀ p, Irr (U p))
  (j : ∀ p, B p →* stabilizer (U p) (theta p))
  [MulAction G Pair]
  (eU : ∀ (g : G) (p : Pair), U p ≃* U (g • p))
  (eB : ∀ (g : G) (p : Pair), B p ≃* B (g • p))
  (hU : ∀ g p (u : U p), (eU g p u : N) = (MulAut.conjNormal g) (u : N))
  (hJ : ∀ g p (b : B p), inclusion (U (g • p)) (theta (g • p))
    (j (g • p) (eB g p b)) =
      (MulAut.conjNormal g) (inclusion (U p) (theta p) (j p b)))
  (htheta : ∀ g p (u : U p), theta (g • p) (eU g p u) = theta p u)
  (hB : ∀ g p (b : B p), (eB g p b : N) = (MulAut.conjNormal g) (b : N))

/-- The original count applies to the constructed occurring index and action,
with both former enriched-action outcomes derived from literal transport. -/
theorem original_count (x : Index N rho U B theta j)
    {C D : Type*} [Group C] [Group D] {s : ℕ}
    (F : C →* C) (Z : Subgroup C) (hZ : Z ≤ Subgroup.center C)
    (K : Subgroup C) (z0 : C)
    (volume : (Fin (2 * s) → ZMod 2) → C)
    (delta : Fin (2 * s) → ZMod 2)
    (hdeltaEven : (∑ k, delta k) = 0)
    (hF : ∀ v, (∑ k, v k) = 0 →
      F (volume v) = z0 ^ (dot delta v).val * volume v)
    (hcomm : ∀ v w, (∑ k, v k) = 0 → (∑ k, w k) = 0 →
      ⁅volume v, volume w⁆ = z0 ^ (dot v w).val)
    (i : G →* C) (hi : Function.Injective i) (q : G →* D)
    (hcoord : ∀ g, move N rho U B theta j eU eB hU hJ htheta g x = x →
      ∃ v : Fin (2 * s) → ZMod 2, (∑ k, v k) = 0 ∧
        ∃ z ∈ Z, i g = volume v * z)
    (obstruction : K →* D)
    (hboundary : ∀ g (v : Fin (2 * s) → ZMod 2), (∑ k, v k) = 0 →
      ∀ z ∈ Z, i g = volume v * z → ∀ a : K,
        (a : C) = F (volume v) * (volume v)⁻¹ → q g = obstruction a)
    (c0 h : Subgroup.center ((B x.1).map N.subtype))
    (hfaith : (OddDOriginalEnrichedStabilizerR55.ambientCharacter
      N rho U B theta j x).realization.centralCharacter c0 ≠ 1)
    (hbase : i ((c0 : (B x.1).map N.subtype) : G) = z0)
    (hvolume : i ((h : (B x.1).map N.subtype) : G) = volume delta)
    (T : Subgroup G) (hker : q.ker = N ⊔ T) (hT : T ≤ Subgroup.center G)
    (hfixBase : ∀ t ∈ T, t • x.1 = x.1)
    (hq : Function.Surjective q) (hD : Nat.card D = 4) :
    letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
    Nat.card (MulAction.orbitRel.Quotient N (MulAction.orbit G x)) = 4 := by
  letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
  let eta := (OddDOriginalEnrichedStabilizerR55.ambientCharacter
    N rho U B theta j x).realization
  have hcov : ∀ g ∈ MulAction.stabilizer G x, ∀ b : (B x.1).map N.subtype,
      ∃ c : (B x.1).map N.subtype, (c : G) = g * (b : G) * g⁻¹ ∧
        eta.character c = eta.character b :=
    OddDOriginalEnrichedStabilizerR55.ambient_covariance
      N rho U B theta j eU eB hU hJ htheta hB x
  have hcoords : ∀ g ∈ MulAction.stabilizer G x,
      ∃ v : Fin (2 * s) → ZMod 2, (∑ k, v k) = 0 ∧
        ∃ z ∈ Z, i g = volume v * z := fun g hg => hcoord g hg
  have hfix : ∀ t ∈ T, t • x = x := fun t ht =>
    OddDOriginalEnrichedStabilizerR55.central_fixed
      N rho U B theta j eU eB hU hJ htheta hB x t (hT ht) (hfixBase t ht)
  exact OddDOriginalEnrichedCaseBOrbitR54.original_enriched_count
    F Z hZ K z0 volume delta hdeltaEven hF hcomm i hi q x hcoords
    obstruction hboundary ((B x.1).map N.subtype) eta c0 h hfaith hbase hvolume hcov
    N T hker hT hfix hq hD

end Feit.OddDOriginalLiteralEnrichedCountR55
