import Feit.SkewFixedPoints
import Mathlib.Tactic.Group

/-! Original Step5 of triality_nonisolated.tex: correct the rational Weyl
inversion coset by Lang on the SAME connected torus. The raw source gives
its geometric representative, its Frobenius displacement in that torus,
and the torus Lang map. The returned j lies in the literal fixed group and
inverts the entire original torus, including its actual finite fixed part.
No rational representative, involution, split lower subgroup or character
extension is assumed. This is the original application of Lang, not a
reconstruction of Lang's theorem or the root-datum classification. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityTorusOriginalInverterR44
open scoped IsMulCommutative

variable {G : Type*} [Group G] (F : G →* G) (T : Subgroup G)
  [IsMulCommutative T] (FT : T →* T)
  (hFT : ∀ t : T, (FT t : G) = F (t : G))
  (n : G) (hdisplacement : n⁻¹ * F n ∈ T)
  (hinversion : ∀ t : T, n * (t : G) * n⁻¹ = (t : G)⁻¹)
  (hLang : Function.Surjective (fun t : T => t⁻¹ * FT t))

include hFT hdisplacement hinversion hLang in
/-- The same Lang correction produces a rational inverter on the full
geometric torus and on its literal intersection with the original S. -/
theorem exists_original_rational_torus_inverter :
    ∃ j : SkewFixedPoints.fixedSubgroup F,
      (∀ t : T, (j : G) * (t : G) * (j : G)⁻¹ = (t : G)⁻¹) ∧
      ∀ x : SkewFixedPoints.fixedSubgroup F, (x : G) ∈ T →
        j * x * j⁻¹ = x⁻¹ := by
  let a : T := ⟨n⁻¹ * F n, hdisplacement⟩
  obtain ⟨t, ht⟩ := hLang a⁻¹
  have ht' : (t : G)⁻¹ * F (t : G) = (a : G)⁻¹ := by
    have h := congrArg Subtype.val ht
    change (t : G)⁻¹ * (FT t : G) = (a : G)⁻¹ at h
    simpa only [hFT] using h
  have htF : F (t : G) = (t : G) * (a : G)⁻¹ := by
    calc
      F (t : G) = (t : G) * ((t : G)⁻¹ * F (t : G)) := by group
      _ = (t : G) * (a : G)⁻¹ := by rw [ht']
  have ha : n * (a : G) = F n := by
    change n * (n⁻¹ * F n) = F n
    group
  have hat : (a : G) * (t : G) = (t : G) * (a : G) :=
    congrArg Subtype.val (mul_comm a t)
  have hfixed : F (n * (t : G)) = n * (t : G) := by
    calc
      F (n * (t : G)) = F n * F (t : G) := map_mul F _ _
      _ = (n * (a : G)) * ((t : G) * (a : G)⁻¹) := by rw [ha, htF]
      _ = n * ((a : G) * (t : G) * (a : G)⁻¹) := by group
      _ = n * (t : G) := by rw [hat]; group
  let j : SkewFixedPoints.fixedSubgroup F := ⟨n * (t : G), hfixed⟩
  have hj : ∀ x : T, (j : G) * (x : G) * (j : G)⁻¹ = (x : G)⁻¹ := by
    intro x
    have htx : (t : G) * (x : G) = (x : G) * (t : G) :=
      congrArg Subtype.val (mul_comm t x)
    change (n * (t : G)) * (x : G) * (n * (t : G))⁻¹ = (x : G)⁻¹
    calc
      _ = n * ((t : G) * (x : G) * (t : G)⁻¹) * n⁻¹ := by group
      _ = n * (x : G) * n⁻¹ := by rw [htx]; group
      _ = (x : G)⁻¹ := hinversion x
  refine ⟨j, hj, ?_⟩
  intro x hx
  exact Subtype.ext (hj ⟨(x : G), hx⟩)

end Feit.TrialityTorusOriginalInverterR44
