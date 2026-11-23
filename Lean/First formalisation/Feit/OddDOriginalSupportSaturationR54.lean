import Feit.OddDOriginalGradedMatchedR54
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Original EFR6 saturation on the SAME finite packet and actual projector
spaces (odd_d_equal_cusps 393--411). The degree lower bound, Taylor total,
actual Clifford subgroup and regular packet action remain internal geometric
inputs. No support equality, unique pair orbit or irreducibility is assumed.
Finite Heisenberg representation theory is not reconstructed here. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.OddDOriginalSupportSaturationR54

private theorem saturated_image {I J : Type} [Fintype I] [Fintype J]
    (f : J → I) (hf : Function.Injective f) (w : I → ℕ) (d : ℕ)
    (hlower : ∀ j, d ≤ w (f j))
    (htotal : (∑ i, w i) ≤ Fintype.card J * d) :
    ∀ i, w i = if i ∈ Finset.univ.image f then d else 0 := by
  classical
  let s := Finset.univ.image f
  have hcard : s.card = Fintype.card J := by
    dsimp only [s]
    rw [Finset.card_image_iff.mpr (fun a _ b _ hab => hf hab), Finset.card_univ]
  have hle (i : I) (_hi : i ∈ Finset.univ) :
      (if i ∈ s then d else 0) ≤ w i := by
    by_cases hi : i ∈ s
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      rw [if_pos hi]
      exact hlower j
    · simp only [if_neg hi, Nat.zero_le]
  have hsum : (∑ i : I, if i ∈ s then d else 0) = Fintype.card J * d := by
    rw [Finset.sum_ite_mem_eq]
    simp only [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_id]
  have heq : (∑ i : I, if i ∈ s then d else 0) = ∑ i, w i :=
    le_antisymm (Finset.sum_le_sum hle) (htotal.trans_eq hsum.symm)
  intro i
  exact ((Finset.sum_eq_sum_iff_of_le hle).mp heq i (Finset.mem_univ i)).symm

variable {N C P D : Type} [Group N] [Finite N]
  [Fintype C] [Fintype P] [Group D] [MulAction D P]

/-- Literal dimension of the whole original isotypic projector space. -/
def projectorDimension (packet : P → Irr N) (U : C → Subgroup N)
    (theta : ∀ c, Irr (U c)) (c : C) (p : P) : ℕ :=
  Module.finrank ℂ (IsotypicStabilizerTraceR2.space
    (packet p).realization.representation (U c) (theta c))

/-- The known minimum on every positive Clifford space and the SAME global
Taylor total force one contributing class and one complete H-orbit, with
all dimensions equal to the minimum. -/
theorem original_dimensions
    (packet : P → Irr N) (U : C → Subgroup N) (theta : ∀ c, Irr (U c))
    (H : Subgroup D) [Fintype H] (c0 : C) (p0 : P) (d : ℕ)
    (hfree : Function.Injective (fun g : D => g • p0))
    (hpos : 0 < projectorDimension packet U theta c0 p0)
    (hstable : ∀ (h : H) (p : P),
      0 < projectorDimension packet U theta c0 p →
      0 < projectorDimension packet U theta c0 ((h : D) • p))
    (hmin : ∀ c p, 0 < projectorDimension packet U theta c p →
      d ≤ projectorDimension packet U theta c p)
    (htotal : (∑ q : C × P, projectorDimension packet U theta q.1 q.2) ≤
      Fintype.card H * d) :
    ∀ c p, projectorDimension packet U theta c p =
      if c = c0 ∧ ∃ h : H, (h : D) • p0 = p then d else 0 := by
  classical
  let f : H → C × P := fun h => (c0, (h : D) • p0)
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact hfree (congrArg Prod.snd hab)
  have hlower (h : H) : d ≤ projectorDimension packet U theta (f h).1 (f h).2 :=
    hmin c0 ((h : D) • p0) (hstable h p0 hpos)
  have hs := saturated_image f hf
    (fun q : C × P => projectorDimension packet U theta q.1 q.2) d hlower htotal
  intro c p
  have hm : (∃ h : H, f h = (c, p)) ↔ c = c0 ∧ ∃ h : H, (h : D) • p0 = p := by
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨(congrArg Prod.fst ha).symm, a, congrArg Prod.snd ha⟩
    · rintro ⟨rfl, a, ha⟩
      exact ⟨a, Prod.ext rfl ha⟩
  have he := hs (c, p)
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at he
  simpa only [hm] using he

/-- Nonzero spaces in a translate can meet the original support only for an
element of H. Thus the actual two H-cosets have disjoint packet supports. -/
theorem original_translate_separation
    (packet : P → Irr N) (U : C → Subgroup N) (theta : ∀ c, Irr (U c))
    (H : Subgroup D) [Fintype H] (c0 : C) (p0 : P) (d : ℕ)
    (hfree : Function.Injective (fun g : D => g • p0))
    (hpos : 0 < projectorDimension packet U theta c0 p0)
    (hstable : ∀ (h : H) (p : P),
      0 < projectorDimension packet U theta c0 p →
      0 < projectorDimension packet U theta c0 ((h : D) • p))
    (hmin : ∀ c p, 0 < projectorDimension packet U theta c p →
      d ≤ projectorDimension packet U theta c p)
    (htotal : (∑ q : C × P, projectorDimension packet U theta q.1 q.2) ≤
      Fintype.card H * d)
    (g : D) (p : P)
    (hp : 0 < projectorDimension packet U theta c0 p)
    (hgp : 0 < projectorDimension packet U theta c0 (g • p)) : g ∈ H := by
  classical
  have hs := original_dimensions packet U theta H c0 p0 d hfree hpos hstable hmin htotal
  have support (q : P) (hq : 0 < projectorDimension packet U theta c0 q) :
      ∃ h : H, (h : D) • p0 = q := by
    by_contra hn
    rw [hs c0 q, if_neg (fun h => hn h.2)] at hq
    exact (Nat.lt_irrefl 0) hq
  obtain ⟨a, ha⟩ := support p hp
  obtain ⟨b, hb⟩ := support (g • p) hgp
  have he : g * (a : D) = (b : D) := by
    apply hfree
    change (g * (a : D)) • p0 = (b : D) • p0
    rw [mul_smul, ha, hb]
  have hg : g = (b : D) * (a : D)⁻¹ := by
    rw [← he, mul_inv_cancel_right]
  rw [hg]
  exact H.mul_mem b.property (H.inv_mem a.property)

end Feit.OddDOriginalSupportSaturationR54
