import Feit.OddDOriginalOccurringFiberR55

/-! The original enriched orbit in odd_d_equal_cusps.tex334-338.
Use the SAME actual projector and its derived occurring-character fibre.
The structural base-pair orbit, identification of its literal enriched
fibre, rational-centralizer embedding and actual action covariance remain
INTERNAL original geometry. No enriched transitivity or count is supplied.
Direct pullback by g is the left action by g inverse. No new action
instance or generic orbit framework is constructed here. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators commutatorElement
namespace Feit.OddDOriginalEnrichedOrbitR55

variable {C Z0 W : Type*} [Group C] [Group Z0] {s : ℕ}
  (F : C →* C)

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
  (B : Subgroup (F.eqLocus (MonoidHom.id C))) [B.Normal] [Finite B]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
  (R : Representation ℂ (F.eqLocus (MonoidHom.id C)) W)
  (z : Z0 →* Subgroup.center B) (lambda : Z0 →* ℂˣ)
  (hscalar : ∀ c : Z0, (R.comp B.subtype) (z c : B) =
    (lambda c : ℂ) • (1 : Module.End ℂ W))
  (hcomm : ∀ u v : B, ⁅u, v⁆ ∈ Subgroup.center B)
  (hpair : ∀ u : B, u ∉ Subgroup.center B →
    ∃ v : B, ∃ c : Z0, (z c : B) = ⁅u, v⁆ ∧ lambda c ≠ 1)
  (d : ℕ) (hindex : (Subgroup.center B).index = d ^ 2)
  (c0 : Z0) (hnegative : (lambda c0 : ℂ) = -1)
  (h : Subgroup.center B)
  (hbase : (((z c0 : B) : (F.eqLocus (MonoidHom.id C))) : C) = z0)
  (hvolume : (((h : B) : (F.eqLocus (MonoidHom.id C))) : C) = volume delta)

variable (htotal : Module.finrank ℂ W = 2 * d)

include hZ hz0 hz02 hdeltaEven hdelta hF hcommVolume hLang
  hscalar hcomm hpair hindex hnegative hbase hvolume htotal in
/-- The same original Lang/Clifford/Taylor construction populates the
base fibre and, through the actual geometric transports, the single
enriched orbit. The coordinate equivalence is the literal identification
of enriched characters above that base pair, not a transitivity premise. -/
theorem exists_original_enriched_orbit
    {A Pair Enriched : Type*} [Group A]
    [MulAction A Pair] [MulAction A Enriched]
    (base : Enriched → Pair)
    (hbaseAction : ∀ a e, base (a • e) = a • base e)
    (p0 : Pair) (hbaseOrbit : ∀ p : Pair, ∃ a : A, a • p0 = p)
    (coordinates : {e : Enriched // base e = p0} ≃
      {eta : Irr B // characterInnerProduct (eta : B → ℂ)
        (Representation.character (R.comp B.subtype)) ≠ 0})
    (lift : (F.eqLocus (MonoidHom.id C)) →* A)
    (hfix : ∀ g, lift g • p0 = p0)
    (htransport : ∀ (g : F.eqLocus (MonoidHom.id C))
      (e : {e : Enriched // base e = p0}) (b : B),
      (coordinates ⟨lift g • e.val,
        (hbaseAction (lift g) e.val).trans (by rw [e.property]; exact hfix g)⟩).val b =
        (coordinates e).val ((MulAut.conjNormal g⁻¹) b)) :
    ∃ e0 : Enriched, base e0 = p0 ∧
      ∀ e : Enriched, ∃ a : A, a • e0 = e := by
  classical
  obtain ⟨r, chi, psi, hne, hdeg, hpdeg, hcensus, hweight, hswap, hfiber⟩ :=
    OddDOriginalOccurringFiberR55.exists_original_occurring_fiber
      F Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
      B R z lambda hscalar hcomm hpair d hindex c0 hnegative h hbase hvolume htotal
  have hchi : characterInnerProduct (chi : B → ℂ)
      (Representation.character (R.comp B.subtype)) ≠ 0 :=
    (hcensus chi).mpr (Or.inl rfl)
  let e0 : {e : Enriched // base e = p0} := coordinates.symm ⟨chi, hchi⟩
  have he0 : (coordinates e0).val = chi :=
    congrArg Subtype.val (coordinates.apply_symm_apply ⟨chi, hchi⟩)
  refine ⟨e0.val, e0.property, ?_⟩
  intro e
  obtain ⟨a, ha⟩ := hbaseOrbit (base e)
  let x : {e : Enriched // base e = p0} := ⟨a⁻¹ • e, by
    rw [hbaseAction, ← ha]
    exact inv_smul_smul a p0⟩
  obtain ⟨g, hg⟩ := hfiber (coordinates x).val (coordinates x).property
  let y : {e : Enriched // base e = p0} := ⟨lift g⁻¹ • e0.val,
    (hbaseAction (lift g⁻¹) e0.val).trans (by rw [e0.property]; exact hfix g⁻¹)⟩
  have hy : coordinates y = coordinates x := by
    apply Subtype.ext
    apply Irr.ext
    intro b
    calc
      (coordinates y).val b = (coordinates e0).val ((MulAut.conjNormal (g⁻¹)⁻¹) b) :=
        htransport g⁻¹ e0 b
      _ = (coordinates x).val b := by
        rw [inv_inv, he0]
        exact (hg b).symm
  have hyval : lift g⁻¹ • e0.val = a⁻¹ • e :=
    congrArg Subtype.val (coordinates.injective hy)
  refine ⟨a * lift g⁻¹, ?_⟩
  rw [mul_smul, hyval, smul_inv_smul]

end Feit.OddDOriginalEnrichedOrbitR55
