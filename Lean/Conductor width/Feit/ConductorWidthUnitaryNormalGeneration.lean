import Feit.ConductorWidthUnitaryRootOrbit
import Feit.ConductorWidthUnitaryEntryB
import Feit.ConductorWidthUnitaryReverseEquiv

/-! Normal generation of the actual SU3 by its central Heisenberg root.
The normal subgroup is shown transitive on nonzero isotropic vectors by
explicit root words; it also contains their exact Heisenberg stabilizer. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthUnitaryHeisenberg
open ConductorWidthUnitary QuadraticFiniteFieldTraceOneR2
variable (q : ℕ) [Fact q.Prime]

theorem normal_scalar_transporter (hq : Admissible q)
    (N : Subgroup (reversingSU3 q)) [N.Normal]
    (hc : reversingHeisenberg q hq (centralGenerator q).val ∈ N)
    (s : (QuadraticField q)ˣ) :
    ∃ g : reversingSU3 q, g ∈ N ∧ g • infinityVector q 1 = infinityVector q s := by
  let b : QuadraticField q := s.val / anti q
  have hb : b ≠ 0 := div_ne_zero s.ne_zero (anti_ne_zero q)
  obtain ⟨u, hu⟩ := entryB_surjective q hq b
  let d := weylElement q * reversingHeisenberg q hq u * (weylElement q)⁻¹
  have hd : d ∈ N := Subgroup.Normal.conj_mem inferInstance _
    (normal_contains_heisenberg q hq N hc u) _
  let v : IsotropicVector q := d • infinityVector q 1
  have hv : v.val 2 = b := by
    have h := congrFun (lower_heisenberg_first q hq u) 2
    exact h.trans hu
  have hv0 : v.val 2 ≠ 0 := hv ▸ hb
  obtain ⟨a, ha⟩ := upper_transporter_last q hq v hv0
  have haN := normal_contains_heisenberg q hq N hc a
  have hact : (reversingHeisenberg q hq a)⁻¹ • v =
      lastVector q (Units.mk0 (v.val 2) hv0) := by
    exact (congrArg (fun x : IsotropicVector q =>
      (reversingHeisenberg q hq a)⁻¹ • x) ha).symm.trans (inv_smul_smul _ _)
  refine ⟨longWeyl q hq * (reversingHeisenberg q hq a)⁻¹ * d,
    N.mul_mem (N.mul_mem (longWeyl_mem q hq N hc) (N.inv_mem haN)) hd, ?_⟩
  simp only [mul_smul]
  change longWeyl q hq • ((reversingHeisenberg q hq a)⁻¹ • v) = _
  rw [hact]
  apply Subtype.ext
  rw [longWeyl_last]
  change ![anti q * v.val 2, 0, 0] = ![s.val, 0, 0]
  rw [hv]
  ext i
  fin_cases i <;> simp [b, anti_ne_zero, mul_div_cancel₀]

theorem normal_last_transporter (hq : Admissible q)
    (N : Subgroup (reversingSU3 q)) [N.Normal]
    (hc : reversingHeisenberg q hq (centralGenerator q).val ∈ N)
    (s : (QuadraticField q)ˣ) :
    ∃ g : reversingSU3 q, g ∈ N ∧ g • infinityVector q 1 = lastVector q s := by
  let t : (QuadraticField q)ˣ := Units.mk0 (-anti q * s.val)
    (mul_ne_zero (neg_ne_zero.mpr (anti_ne_zero q)) s.ne_zero)
  obtain ⟨g, hg, hact⟩ := normal_scalar_transporter q hq N hc t
  refine ⟨longWeyl q hq * g, N.mul_mem (longWeyl_mem q hq N hc) hg, ?_⟩
  rw [mul_smul, hact]
  apply Subtype.ext
  rw [longWeyl_first]
  change ![0, 0, -(anti q)⁻¹ * (-anti q * s.val)] = ![0, 0, s.val]
  ext i
  fin_cases i <;> simp [anti_ne_zero]

theorem normal_isotropic_transporter (hq : Admissible q)
    (N : Subgroup (reversingSU3 q)) [N.Normal]
    (hc : reversingHeisenberg q hq (centralGenerator q).val ∈ N)
    (v : IsotropicVector q) :
    ∃ g : reversingSU3 q, g ∈ N ∧ g • infinityVector q 1 = v := by
  obtain ⟨p, rfl⟩ := isotropicChartMap_surjective q v
  rcases p with s | ⟨s, p⟩
  · exact normal_scalar_transporter q hq N hc s
  · obtain ⟨u, hu⟩ := upper_chart_transporter q hq s p
    obtain ⟨g, hg, hact⟩ := normal_last_transporter q hq N hc s
    refine ⟨reversingHeisenberg q hq u * g,
      N.mul_mem (normal_contains_heisenberg q hq N hc u) hg, ?_⟩
    rw [mul_smul, hact]
    exact hu

theorem normal_eq_top_of_central_generator (hq : Admissible q)
    (N : Subgroup (reversingSU3 q)) [N.Normal]
    (hc : reversingHeisenberg q hq (centralGenerator q).val ∈ N) : N = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨a, ha, hact⟩ := normal_isotropic_transporter q hq N hc
    (g • infinityVector q 1)
  have hs : a⁻¹ * g ∈ MulAction.stabilizer (reversingSU3 q) (infinityVector q 1) := by
    change (a⁻¹ * g) • infinityVector q 1 = infinityVector q 1
    rw [mul_smul, ← hact]
    exact inv_smul_smul _ _
  rw [reversing_stabilizer_eq_range q hq] at hs
  obtain ⟨u, hu⟩ := hs
  have hm : a⁻¹ * g ∈ N := hu ▸ normal_contains_heisenberg q hq N hc u
  simpa only [mul_inv_cancel_left] using N.mul_mem ha hm

theorem central_generator_normalClosure (hq : Admissible q) :
    Subgroup.normalClosure
      ({inclusion q hq (centralGenerator q).val} : Set (SU3 q)) = ⊤ := by
  let N : Subgroup (SU3 q) := Subgroup.normalClosure
    ({inclusion q hq (centralGenerator q).val} : Set (SU3 q))
  let M : Subgroup (reversingSU3 q) := N.comap (reversingEquiv q).toMonoidHom
  have hc : reversingHeisenberg q hq (centralGenerator q).val ∈ M :=
    Subgroup.subset_normalClosure (Set.mem_singleton _)
  have hM := normal_eq_top_of_central_generator q hq M hc
  apply top_unique
  intro g _
  have hg : (reversingEquiv q).symm g ∈ M := hM ▸ Subgroup.mem_top _
  change reversingEquiv q ((reversingEquiv q).symm g) ∈ N at hg
  simpa only [MulEquiv.apply_symm_apply] using hg

end Feit.ConductorWidthUnitaryHeisenberg
