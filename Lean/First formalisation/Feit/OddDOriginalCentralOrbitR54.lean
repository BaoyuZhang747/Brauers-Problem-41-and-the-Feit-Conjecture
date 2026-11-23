import Feit.OddDOriginalSignOrbitR54

/-! The original central-action attachment to the A/B sign calculation.
The diagonal map has kernel N join T, where T is the central rational
scalar subgroup fixing the original point. Centrality makes it fix the
entire SAME G-orbit, so N and ker(q) have the same orbit relation there.
The final A/B counts invoke the actual sign-image/Lang construction; no
orbit count, stabilizer-image or relation equality is an input.

Actual finite-model, quotient-kernel, central-action and volume/Frobenius
population remain INTERNAL geometry. This does not identify a different
pair action, cover case C, or count enriched pairs. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.OddDOriginalCentralOrbitR54
open OddDOriginalRationalSwapR54 KernelOrbitStabilizerQuotientR3

section Central
variable {G D X : Type*} [Group G] [Group D] [MulAction G X]

private theorem central_fix_orbit (x : X) (T : Subgroup G)
    (hT : T ≤ Subgroup.center G) (hfix : ∀ t ∈ T, t • x = x)
    (y : MulAction.orbit G x) (t : G) (ht : t ∈ T) : t • (y : X) = y := by
  obtain ⟨g, hg⟩ := y.property
  change g • x = (y : X) at hg
  rw [← hg, ← mul_smul, (Subgroup.mem_center_iff.mp (hT ht) g).symm,
    mul_smul, hfix t ht]

/-- The two actual subgroup actions have the same orbit relation on G.x.
The reverse direction removes the central factor from a literal kernel
representative; it does not assume the desired orbit identification. -/
theorem original_orbit_rel (q : G →* D) (x : X) (N T : Subgroup G) [N.Normal]
    (hker : q.ker = N ⊔ T) (hT : T ≤ Subgroup.center G)
    (hfix : ∀ t ∈ T, t • x = x) (y z : MulAction.orbit G x) :
    MulAction.orbitRel N (MulAction.orbit G x) y z ↔
      MulAction.orbitRel q.ker (MulAction.orbit G x) y z := by
  change y ∈ MulAction.orbit N z ↔ y ∈ MulAction.orbit q.ker z
  rw [MulAction.mem_subgroup_orbit_iff, MulAction.mem_subgroup_orbit_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hnker : (n : G) ∈ q.ker := by
      rw [hker]
      exact (le_sup_left : N ≤ N ⊔ T) n.property
    exact ⟨⟨(n : G), hnker⟩, hn⟩
  · rintro ⟨k, hk⟩
    have hkmem : (k : G) ∈ N ⊔ T := by
      rw [← hker]
      exact k.property
    obtain ⟨n, hn, t, ht, hnt⟩ := Subgroup.mem_sup_of_normal_left.mp hkmem
    refine ⟨⟨n, hn⟩, ?_⟩
    change n • (z : X) = (y : X)
    change (k : G) • (z : X) = (y : X) at hk
    rw [← hnt, mul_smul, central_fix_orbit x T hT hfix z t ht] at hk
    exact hk

private def original_orbits_equiv (q : G →* D) (x : X)
    (N T : Subgroup G) [N.Normal] (hker : q.ker = N ⊔ T)
    (hT : T ≤ Subgroup.center G) (hfix : ∀ t ∈ T, t • x = x) :
    MulAction.orbitRel.Quotient N (MulAction.orbit G x) ≃
      MulAction.orbitRel.Quotient q.ker (MulAction.orbit G x) :=
  Quotient.congrRight (original_orbit_rel q x N T hker hT hfix)
end Central

section Signs
variable {C G D X : Type*} [Group C] [Group G] [Group D] [MulAction G X]
  {s : ℕ}
  (F : C →* C) (Z : Subgroup C) (hZ : Z ≤ Subgroup.center C)
  (K : Subgroup C) (hK : K ≤ Z) (z0 : C) (hz0 : z0 ∈ K)
  (volume : (Fin (2 * s) → ZMod 2) → C)
  (delta : Fin (2 * s) → ZMod 2)
  (hF : ∀ v, (∑ i, v i) = 0 →
    F (volume v) = z0 ^ (dot delta v).val * volume v)
  (hLang : ∀ a ∈ Z, ∃ z ∈ Z, z⁻¹ * F z = a)
  (i : G →* C)
  (hfixed : ∀ c, F c = c → ∃ g, i g = c)
  (q : G →* D) (x : X)
  (hcoord : ∀ g ∈ MulAction.stabilizer G x,
    ∃ v : Fin (2 * s) → ZMod 2, (∑ j, v j) = 0 ∧
      ∃ z ∈ Z, i g = volume v * z)
  (hstabilize : ∀ g (v : Fin (2 * s) → ZMod 2), (∑ j, v j) = 0 →
    ∀ z ∈ Z, i g = volume v * z → g ∈ MulAction.stabilizer G x)
  (obstruction : K →* D)
  (hboundary : ∀ g (v : Fin (2 * s) → ZMod 2), (∑ j, v j) = 0 →
    ∀ z ∈ Z, i g = volume v * z → ∀ a : K,
      (a : C) = F (volume v) * (volume v)⁻¹ → q g = obstruction a)

variable (N T : Subgroup G) [N.Normal]
  (hker : q.ker = N ⊔ T) (hT : T ≤ Subgroup.center G)
  (hfix : ∀ t ∈ T, t • x = x)

include hZ hK hz0 hF hLang hfixed hcoord hstabilize hboundary hker hT hfix in
/-- Original case A has four N-orbits, with the sign-image calculation
and the central-action identification both derived on the same point. -/
theorem original_case_A (hq : Function.Surjective q) (hD : Nat.card D = 4)
    (c : ZMod 2) (hdelta : ∀ j, delta j = c) :
    Nat.card (MulAction.orbitRel.Quotient N (MulAction.orbit G x)) = 4 := by
  have hc := (OddDOriginalSignOrbitR54.original_case_A F Z hZ K hK z0 hz0
    volume delta hF hLang i hfixed q x hcoord hstabilize obstruction hboundary
    hq hD c hdelta).2
  exact (Nat.card_congr (original_orbits_equiv q x N T hker hT hfix)).trans hc

include hZ hK hz0 hF hLang hfixed hcoord hstabilize hboundary hker hT hfix in
/-- Original case B has two N-orbits. The nontrivial sign image is
constructed by the same two-coordinate volume and central Lang lift. -/
theorem original_case_B (hq : Function.Surjective q) (hD : Nat.card D = 4)
    (hz02 : z0 * z0 = 1) (hzeta : obstruction ⟨z0, hz0⟩ ≠ 1)
    (hdelta : ¬ ∀ j k, delta j = delta k) :
    Nat.card (MulAction.orbitRel.Quotient N (MulAction.orbit G x)) = 2 := by
  have hc := (OddDOriginalSignOrbitR54.original_case_B F Z hZ K hK z0 hz0
    volume delta hF hLang i hfixed q x hcoord hstabilize obstruction hboundary
    hq hD hz02 hzeta hdelta).2
  exact (Nat.card_congr (original_orbits_equiv q x N T hker hT hfix)).trans hc
end Signs
end Feit.OddDOriginalCentralOrbitR54
