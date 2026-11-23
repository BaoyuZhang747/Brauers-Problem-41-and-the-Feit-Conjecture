import Feit.OddDOriginalEnrichedStabilizerR55
import Feit.OddDOriginalEnrichedCaseBOrbitR54

/-! Case-B fibre separation for the literal original enriched indices.
The actual N-kernel and same centralizer boundary force the volume sign
zero. Its volume is then F-fixed; the remaining central factor acts trivially
by conjugation. Thus an N-element fixing the refined geometric base acts
on its actual E^F subgroup by an inner automorphism, fixing every occurring
irreducible. This proves injectivity into the SAME N-orbit quotient.

The geometric lift of the refined (X,gamma) stabilizer, actual E^F image,
centralizer volume normal form and nontrivial z0 boundary are INTERNAL.
No identification with the larger U/theta stabilizer is asserted. No
stabilizer factorization, index inequivalence, orbit count or hcard is input.
The current manuscript297-306 supplies the boundary inference, not a new
universal background theorem. The original projector/character is unchanged. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.OddDOriginalFiberSeparationR56
open IsotypicStabilizerTraceR2 OddDOriginalEnrichedIndicesR55
open OddDOriginalRationalSwapR54

section Centralizer
variable {C G D : Type} [Group C] [Group G] [Group D] {s : ℕ}
  (F : C →* C) (Z E : Subgroup C) (hZ : Z ≤ Subgroup.center C)
  (z0 : C) (volume : (Fin (2*s) → ZMod 2) → C)
  (delta : Fin (2*s) → ZMod 2)
  (hF : ∀ v, (∑ k, v k) = 0 →
    F (volume v) = z0 ^ (dot delta v).val * volume v)
  (hE : ∀ v, (∑ k, v k) = 0 → volume v ∈ E)
  (phi : F.eqLocus (MonoidHom.id C) →* G)
  (B0 : Subgroup (F.eqLocus (MonoidHom.id C)))
  (hB0 : B0 = E.comap (F.eqLocus (MonoidHom.id C)).subtype)
  (q : G →* D) (epsilon : D) (hepsilon : epsilon ≠ 1)
  (hboundary : ∀ c : F.eqLocus (MonoidHom.id C),
    ∀ v : Fin (2*s) → ZMod 2, (∑ k, v k) = 0 →
    ∀ z ∈ Z, (c : C) = volume v * z → q (phi c) = epsilon ^ (dot delta v).val)

include hF hE hB0 hepsilon hboundary in
/-- The actual kernel condition forces the SAME volume into E^F. -/
theorem original_fixed_volume
    (c : F.eqLocus (MonoidHom.id C)) (hc : q (phi c) = 1)
    (v : Fin (2*s) → ZMod 2) (hv : (∑ k, v k) = 0)
    (z : C) (hz : z ∈ Z) (hcz : (c : C) = volume v * z) :
    dot delta v = 0 ∧ ∃ e : B0, (((e : F.eqLocus (MonoidHom.id C)) : C)) = volume v := by
  have hd : dot delta v = 0 := by
    by_contra hn
    have ho : dot delta v = 1 :=
      (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hn
    have he := (hboundary c v hv z hz hcz).symm.trans hc
    have hval : (dot delta v).val = 1 := by rw [ho]; rfl
    apply hepsilon
    simpa only [hval, pow_one] using he
  have hfixed : F (volume v) = volume v := by
    rw [hF v hv, hd]
    simp
  let e : F.eqLocus (MonoidHom.id C) := ⟨volume v, hfixed⟩
  have he : e ∈ B0 := by
    rw [hB0]
    exact hE v hv
  exact ⟨hd, ⟨⟨e, he⟩, rfl⟩⟩

include hZ hF hE hB0 hepsilon hboundary in
/-- The remaining central factor gives literal inner conjugation on the
same subgroup image. There is no supplied inner-action conclusion. -/
theorem original_inner_conjugation
    (N : Subgroup G) (B : Subgroup N)
    (himage : B0.map phi = B.map N.subtype)
    (c : F.eqLocus (MonoidHom.id C)) (hc : q (phi c) = 1)
    (v : Fin (2*s) → ZMod 2) (hv : (∑ k, v k) = 0)
    (z : C) (hz : z ∈ Z) (hcz : (c : C) = volume v * z) :
    ∃ b : B, ∀ t : B,
      phi c * ((t : N) : G) * (phi c)⁻¹ =
        (((b * t * b⁻¹ : B) : N) : G) := by
  obtain ⟨_hd, e, he⟩ := original_fixed_volume F Z E z0 volume delta hF hE
    phi B0 hB0 q epsilon hepsilon hboundary c hc v hv z hz hcz
  have hemem : phi (e : F.eqLocus (MonoidHom.id C)) ∈ B.map N.subtype := by
    rw [← himage]
    exact Subgroup.mem_map.mpr ⟨e, e.property, rfl⟩
  obtain ⟨b, hb, hbe⟩ := Subgroup.mem_map.mp hemem
  refine ⟨⟨b, hb⟩, ?_⟩
  intro t
  have htmem : ((t : N) : G) ∈ B0.map phi := by
    rw [himage]
    exact Subgroup.mem_map.mpr ⟨t, t.property, rfl⟩
  obtain ⟨u, _hu, htu⟩ := Subgroup.mem_map.mp htmem
  have hcj : c * u * c⁻¹ =
      (e : F.eqLocus (MonoidHom.id C)) * u * (e : F.eqLocus (MonoidHom.id C))⁻¹ := by
    apply Subtype.ext
    change (c : C) * (u : C) * (c : C)⁻¹ =
      ((e : F.eqLocus (MonoidHom.id C)) : C) * (u : C) *
        ((e : F.eqLocus (MonoidHom.id C)) : C)⁻¹
    rw [hcz, he]
    have hzcomm : Commute z (u : C) :=
      (Subgroup.mem_center_iff.mp (hZ hz) (u : C)).symm
    calc
      (volume v * z) * (u : C) * (volume v * z)⁻¹ =
          volume v * (z * (u : C) * z⁻¹) * (volume v)⁻¹ := by
            simp only [mul_inv_rev, mul_assoc]
      _ = volume v * (u : C) * (volume v)⁻¹ := by
        rw [hzcomm.eq]
        simp only [mul_assoc, mul_inv_cancel, mul_one]
  have heq := congrArg phi hcj
  change phi c * ((t : N) : G) * (phi c)⁻¹ =
    (b : G) * ((t : N) : G) * (b : G)⁻¹
  simpa only [map_mul, map_inv, htu, ← hbe, Subgroup.subtype_apply] using heq
end Centralizer

section Index
variable {G Pair C D : Type} [Group G] [Finite G] [Group C] [Group D] {s : ℕ}
  (N : Subgroup G) [N.Normal] (rho : Irr G)
  (U B : Pair → Subgroup N) (theta : ∀ p, Irr (U p))
  (j : ∀ p, B p →* stabilizer (U p) (theta p))
  [MulAction G Pair]
  (eU : ∀ g p, U p ≃* U (g • p)) (eB : ∀ g p, B p ≃* B (g • p))
  (hU : ∀ g p (u : U p), (eU g p u : N) = MulAut.conjNormal g (u : N))
  (hJ : ∀ g p (b : B p), inclusion (U (g • p)) (theta (g • p))
    (j (g • p) (eB g p b)) = MulAut.conjNormal g (inclusion (U p) (theta p) (j p b)))
  (htheta : ∀ g p (u : U p), theta (g • p) (eU g p u) = theta p u)
  (hB : ∀ g p (b : B p), (eB g p b : N) = MulAut.conjNormal g (b : N))

private theorem equal_index_value (x y : Index N rho U B theta j) (h : x = y)
    (b : B x.1) (c : B y.1) (hbc : (b : N) = (c : N)) :
    x.2.val b = y.2.val c := by
  cases h
  have he : b = c := Subtype.ext hbc
  cases he
  rfl

/-- Kernel boundary and actual refined-base lift separate the literal
occurring characters in the SAME N-orbit quotient. -/
theorem original_fiber_quotient_injective
    (p : Pair) (F : C →* C) (Z E : Subgroup C) (hZ : Z ≤ Subgroup.center C)
    (z0 : C) (volume : (Fin (2*s) → ZMod 2) → C)
    (delta : Fin (2*s) → ZMod 2)
    (hF : ∀ v, (∑ k, v k) = 0 → F (volume v) = z0 ^ (dot delta v).val * volume v)
    (hE : ∀ v, (∑ k, v k) = 0 → volume v ∈ E)
    (phi : F.eqLocus (MonoidHom.id C) →* G)
    (B0 : Subgroup (F.eqLocus (MonoidHom.id C)))
    (hB0 : B0 = E.comap (F.eqLocus (MonoidHom.id C)).subtype)
    (himage : B0.map phi = (B p).map N.subtype)
    (q : G →* D) (hker : N ≤ q.ker) (epsilon : D) (hepsilon : epsilon ≠ 1)
    (hboundary : ∀ c : F.eqLocus (MonoidHom.id C),
      ∀ v : Fin (2*s) → ZMod 2, (∑ k, v k) = 0 →
      ∀ z ∈ Z, (c : C) = volume v * z → q (phi c) = epsilon ^ (dot delta v).val)
    (hlift : ∀ n : N, (n : G) • p = p →
      ∃ c : F.eqLocus (MonoidHom.id C), phi c = (n : G))
    (hcoord : ∀ c : F.eqLocus (MonoidHom.id C),
      ∃ v : Fin (2*s) → ZMod 2, (∑ k, v k) = 0 ∧
        ∃ z ∈ Z, (c : C) = volume v * z) :
    letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
    Function.Injective (fun eta : Occurring N rho U B theta j p =>
      (Quotient.mk _ (⟨p, eta⟩ : Index N rho U B theta j) :
        MulAction.orbitRel.Quotient N (Index N rho U B theta j))) := by
  letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
  intro eta xi heq
  have horbit : (⟨p, eta⟩ : Index N rho U B theta j) ∈
      MulAction.orbit N (⟨p, xi⟩ : Index N rho U B theta j) := Quotient.exact heq
  obtain ⟨n, hn⟩ := MulAction.mem_orbit_iff.mp horbit
  change (n : G) • (⟨p, xi⟩ : Index N rho U B theta j) = ⟨p, eta⟩ at hn
  have hp : (n : G) • p = p := congrArg Sigma.fst hn
  obtain ⟨c, hcn⟩ := hlift n hp
  obtain ⟨v, hv, z, hz, hcz⟩ := hcoord c
  have hc : q (phi c) = 1 := by
    rw [hcn]
    exact hker n.property
  obtain ⟨b, hb⟩ := original_inner_conjugation F Z E hZ z0 volume delta hF hE
    phi B0 hB0 q epsilon hepsilon hboundary N (B p) himage c hc v hv z hz hcz
  apply Subtype.ext
  apply Irr.ext
  intro t
  have hbt : (eB (n : G) p t : N) = ((b * t * b⁻¹ : B p) : N) := by
    apply Subtype.ext
    have he := congrArg (fun x : N => (x : G)) (hB (n : G) p t)
    exact he.trans (by
      change (n : G) * ((t : N) : G) * (n : G)⁻¹ =
        (((b * t * b⁻¹ : B p) : N) : G)
      simpa only [hcn] using hb t)
  have he := equal_index_value N rho U B theta j
    ((n : G) • (⟨p, xi⟩ : Index N rho U B theta j)) ⟨p, eta⟩ hn
    (eB (n : G) p t) (b * t * b⁻¹) hbt
  have ha := OddDOriginalEnrichedActionR55.action_character N rho U B theta j
    eU eB hU hJ htheta hB (n : G) ⟨p, xi⟩ t
  exact (Irr.apply_conj eta.val t b).symm.trans (he.symm.trans ha)
end Index
end Feit.OddDOriginalFiberSeparationR56
