import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.Group

/-! Explicit fixed-point obstruction for an actual central group quotient.
The endomorphism fixes the kernel pointwise. Representatives are supplied
by the genuine quotient projection; no surjectivity on fixed points is
assumed. The eventual SL8 application proves all hypotheses concretely. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.CentralQuotientFixedObstruction

variable {G : Type*} [Group G]
variable (C : Subgroup G) [C.Normal] (F : G →* G)
variable (hfix : ∀ c ∈ C, F c = c)

def quotientEndomorphism : G ⧸ C →* G ⧸ C :=
  QuotientGroup.map C C F (fun c hc => by change F c ∈ C; rw [hfix c hc]; exact hc)

def sourceFixed : Subgroup G := F.eqLocus (MonoidHom.id G)

def targetFixed : Subgroup (G ⧸ C) :=
  (quotientEndomorphism C F hfix).eqLocus (MonoidHom.id _)

def fixedProjection : sourceFixed F →* targetFixed C F hfix where
  toFun g := ⟨QuotientGroup.mk' C g.1, by
    change QuotientGroup.mk' C (F g.1) = QuotientGroup.mk' C g.1
    rw [show F g.1 = g.1 from g.2]⟩
  map_one' := by apply Subtype.ext; exact map_one _
  map_mul' g h := by apply Subtype.ext; exact map_mul _ _ _

def difference (g : G) : G := F g * g⁻¹

theorem difference_mem (g : G)
    (hg : quotientEndomorphism C F hfix (QuotientGroup.mk' C g) = QuotientGroup.mk' C g) :
    difference F g ∈ C := by
  apply (QuotientGroup.eq_one_iff _).mp
  change QuotientGroup.mk' C (F g * g⁻¹) = 1
  rw [map_mul, map_inv]
  change quotientEndomorphism C F hfix (QuotientGroup.mk' C g) *
    (QuotientGroup.mk' C g)⁻¹ = 1
  rw [hg, mul_inv_cancel]

variable (hcentral : C ≤ Subgroup.center G)

include hfix hcentral in
theorem difference_independent (g h : G)
    (he : QuotientGroup.mk' C g = QuotientGroup.mk' C h) :
    difference F g = difference F h := by
  let c := g * h⁻¹
  have hc : c ∈ C := by
    simpa only [div_eq_mul_inv] using (QuotientGroup.eq_iff_div_mem.mp he : g / h ∈ C)
  have hg : g = c * h := by simp [c]
  have hcomm := Subgroup.mem_center_iff.mp (hcentral hc) (F h * h⁻¹)
  change F g * g⁻¹ = F h * h⁻¹
  rw [hg, map_mul, hfix c hc, mul_inv_rev]
  calc
    c * F h * (h⁻¹ * c⁻¹) = (c * (F h * h⁻¹)) * c⁻¹ := by group
    _ = ((F h * h⁻¹) * c) * c⁻¹ := by rw [← hcomm]
    _ = F h * h⁻¹ := by group

include hcentral in
theorem difference_mul (g h : G) (hh : difference F h ∈ C) :
    difference F (g * h) = difference F g * difference F h := by
  have hcomm := Subgroup.mem_center_iff.mp (hcentral hh) g⁻¹
  dsimp only [difference] at hcomm
  change F (g * h) * (g * h)⁻¹ = (F g * g⁻¹) * (F h * h⁻¹)
  rw [map_mul, mul_inv_rev]
  calc
    F g * F h * (h⁻¹ * g⁻¹) = F g * ((F h * h⁻¹) * g⁻¹) := by group
    _ = F g * (g⁻¹ * (F h * h⁻¹)) := by rw [← hcomm]
    _ = (F g * g⁻¹) * (F h * h⁻¹) := by group

def representative (t : targetFixed C F hfix) : G :=
  (QuotientGroup.mk'_surjective C t.1).choose

@[simp] theorem representative_spec (t : targetFixed C F hfix) :
    QuotientGroup.mk' C (representative C F hfix t) = t.1 :=
  (QuotientGroup.mk'_surjective C t.1).choose_spec

def obstructionValue (t : targetFixed C F hfix) : C :=
  ⟨difference F (representative C F hfix t),
    difference_mem C F hfix _ (by rw [representative_spec]; exact t.2)⟩

include hcentral in
theorem obstructionValue_eq (t : targetFixed C F hfix) (g : G)
    (hg : QuotientGroup.mk' C g = t.1) :
    (obstructionValue C F hfix t).1 = difference F g :=
  difference_independent C F hfix hcentral _ _ ((representative_spec C F hfix t).trans hg.symm)

def obstruction : targetFixed C F hfix →* C where
  toFun := obstructionValue C F hfix
  map_one' := by
    apply Subtype.ext
    rw [obstructionValue_eq C F hfix hcentral 1 1 (map_one _)]
    simp [difference]
  map_mul' t u := by
    apply Subtype.ext
    rw [obstructionValue_eq C F hfix hcentral (t * u)
      (representative C F hfix t * representative C F hfix u) (by
        rw [map_mul, representative_spec, representative_spec]; rfl)]
    exact difference_mul C F hcentral _ _ (obstructionValue C F hfix u).2

theorem obstruction_eq_difference (t : targetFixed C F hfix) (g : G)
    (hg : QuotientGroup.mk' C g = t.1) :
    (obstruction C F hfix hcentral t).1 = F g * g⁻¹ :=
  obstructionValue_eq C F hfix hcentral t g hg

theorem obstruction_one_iff (t : targetFixed C F hfix) :
    obstruction C F hfix hcentral t = 1 ↔
      ∃ g : G, QuotientGroup.mk' C g = t.1 ∧ F g = g := by
  constructor
  · intro ht
    refine ⟨representative C F hfix t, representative_spec C F hfix t, ?_⟩
    have h : F (representative C F hfix t) * (representative C F hfix t)⁻¹ = 1 :=
      congrArg Subtype.val ht
    exact mul_inv_eq_one.mp h
  · rintro ⟨g, hg, hf⟩
    apply Subtype.ext
    rw [obstruction_eq_difference C F hfix hcentral t g hg, hf]
    exact mul_inv_cancel g

theorem obstruction_kernel :
    (obstruction C F hfix hcentral).ker = (fixedProjection C F hfix).range := by
  ext t
  constructor
  · intro ht
    obtain ⟨g, hg, hf⟩ := (obstruction_one_iff C F hfix hcentral t).mp ht
    exact ⟨⟨g, hf⟩, Subtype.ext hg⟩
  · rintro ⟨g, rfl⟩
    exact (obstruction_one_iff C F hfix hcentral _).mpr ⟨g.1, rfl, g.2⟩

end Feit.CentralQuotientFixedObstruction
