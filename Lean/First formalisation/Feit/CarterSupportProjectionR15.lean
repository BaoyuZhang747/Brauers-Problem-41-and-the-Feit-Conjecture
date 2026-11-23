import Feit.ParabolicLeviProjectionR13
import Mathlib.GroupTheory.PGroup

/-! A conditional support reduction through the actual Levi projection.
The no-normal-p-subgroup condition below is an explicit unresolved structural
seam; this file does not assert it for an original Carter Levi. -/

noncomputable section

namespace Feit.CarterSupportProjectionR15

open ParabolicLeviProjectionR13

variable {G : Type*} [Group G]
variable (P L R : Subgroup G) (hLP : L ≤ P) (hRP : R ≤ P)
variable (hdis : L ⊓ R = ⊥)
variable (hfactor : ∀ x : P, ∃ l : L, ∃ r : R, (x : G) = l * r)
variable [hRN : (R.subgroupOf P).Normal]

theorem projection_eq_one_iff (x : P) :
    projection P L R hLP hRP hdis hfactor x = 1 ↔ (x : G) ∈ R := by
  constructor
  · intro hx
    obtain ⟨l, r, hxr⟩ := hfactor x
    have hl : l = 1 :=
      (projection_of_factor P L R hLP hRP hdis hfactor x l r hxr).symm.trans hx
    have hval : (x : G) = (r : G) := by simpa [hl] using hxr
    rw [hval]
    exact r.property
  · intro hx
    exact projection_radical P L R hLP hRP hdis hfactor ⟨(x : G), hx⟩

theorem projection_image_normal (Q : Subgroup G) (hLQ : L ≤ Subgroup.normalizer Q) :
    ((Q.subgroupOf P).map (projection P L R hLP hRP hdis hfactor)).Normal := by
  constructor
  intro z hz l
  obtain ⟨x, hx, hxz⟩ := Subgroup.mem_map.mp hz
  refine Subgroup.mem_map.mpr
    ⟨Subgroup.inclusion hLP l * x * (Subgroup.inclusion hLP l)⁻¹, ?_, ?_⟩
  · change (l : G) * (x : G) * (l : G)⁻¹ ∈ Q
    exact ((Subgroup.mem_normalizer_iff.mp (hLQ l.property)) (x : G)).mp hx
  · rw [map_mul, map_mul, map_inv, projection_levi, hxz]

include hLP hRP hdis hfactor hRN in
theorem normalized_p_subgroup_le_radical (p : ℕ) (Q : Subgroup G) (hQP : Q ≤ P)
    (hQ : IsPGroup p Q) (hLQ : L ≤ Subgroup.normalizer Q)
    (hcore : ∀ H : Subgroup L, H.Normal → IsPGroup p H → H = ⊥) : Q ≤ R := by
  let π := projection P L R hLP hRP hdis hfactor
  let A := (Q.subgroupOf P).map π
  have hA : A.Normal := projection_image_normal P L R hLP hRP hdis hfactor Q hLQ
  have hpA : IsPGroup p A := (hQ.comap_subtype (K := P)).map π
  have hAbot : A = ⊥ := hcore A hA hpA
  intro q hq
  let x : P := ⟨q, hQP hq⟩
  have hxA : π x ∈ A := Subgroup.mem_map.mpr ⟨x, hq, rfl⟩
  have hx : π x = 1 := by
    rw [hAbot] at hxA
    exact Subgroup.mem_bot.mp hxA
  exact (projection_eq_one_iff P L R hLP hRP hdis hfactor x).mp hx

include hLP hRP hdis hfactor hRN in
theorem inverse_conjugate_intersection_le_radical (p : ℕ) (hR : IsPGroup p R)
    (n : G) (hn : n ∈ Subgroup.normalizer L)
    (hcore : ∀ H : Subgroup L, H.Normal → IsPGroup p H → H = ⊥) :
    R.map (MulAut.conj n⁻¹).toMonoidHom ⊓ P ≤ R := by
  have hLNR : L ≤ Subgroup.normalizer R :=
    hLP.trans (Subgroup.le_normalizer_of_normal_subgroupOf hRP)
  have hLNQ : L ≤ Subgroup.normalizer (R.map (MulAut.conj n⁻¹).toMonoidHom) := by
    intro l hl
    apply R.le_normalizer_map (MulAut.conj n⁻¹).toMonoidHom
    refine Subgroup.mem_map.mpr ⟨n * l * n⁻¹, ?_, ?_⟩
    · exact hLNR (((Subgroup.mem_normalizer_iff.mp hn) l).mp hl)
    · simp [MulAut.conj_apply, mul_assoc]
  have hLNP : L ≤ Subgroup.normalizer P := hLP.trans P.le_normalizer
  apply normalized_p_subgroup_le_radical P L R hLP hRP hdis hfactor p
    (R.map (MulAut.conj n⁻¹).toMonoidHom ⊓ P) inf_le_right
    (hR.map (MulAut.conj n⁻¹).toMonoidHom).to_inf_left
    (fun l hl => Subgroup.inf_normalizer_le_normalizer_inf ⟨hLNQ hl, hLNP hl⟩)
    hcore

end Feit.CarterSupportProjectionR15
