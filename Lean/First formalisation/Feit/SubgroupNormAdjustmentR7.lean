import Feit.SemidirectFrobeniusRootR7

/-! A left adjustment in an actual subgroup, with its exact restricted action.
The norm equation is obtained from the power Lang map. Rationality of the
product and the original-root conjugator are conclusions, not premises. -/
noncomputable section
namespace Feit.SubgroupNormAdjustmentR7
open CorrectedAutomorphismNormR6 OrderedNormLeftAdjustmentR7 SemidirectFrobeniusRootR7
variable {G H : Type*} [Group G] [Group H]

theorem map_norm (j : H →* G) (tau : MulAut H) (a : MulAut G)
    (hsquare : ∀ x, j (tau x)=a (j x)) (x : H) (r : ℕ) :
    j (orderedNorm tau x r)=orderedNorm a (j x) r := by
  induction r with
  | zero => exact map_one j
  | succ r ih => rw [orderedNorm_succ,map_mul,hsquare,ih,orderedNorm_succ]

theorem exists_subgroup_adjustment (f : MulAut G) (r : ℕ) (y : G)
    (M : Subgroup G) (tau : MulAut M)
    (hsquare : ∀ l : M, (tau l).val=(MulAut.conj y*f) l.val)
    (hdefect : orderedNorm f y r∈M)
    (hLang : Function.Surjective (fun u : M => u⁻¹*(tau^r) u)) :
    ∃ l : M, orderedNorm (MulAut.conj y*f) l.val r=(orderedNorm f y r)⁻¹ ∧
      orderedNorm f (l.val*y) r=1 := by
  let target : M := ⟨(orderedNorm f y r)⁻¹,M.inv_mem hdefect⟩
  obtain ⟨l,hl⟩ := norm_surjective tau r hLang target
  have hv := congrArg Subtype.val hl
  change M.subtype (orderedNorm tau l r)=(orderedNorm f y r)⁻¹ at hv
  rw [map_norm M.subtype tau (MulAut.conj y*f) hsquare] at hv
  exact ⟨l,hv,left_norm_cancellation f y l.val r hv⟩

theorem rational_left_adjustment (f F : MulAut G) (r : ℕ) (hroot : f^r=F)
    (y : G) (M : Subgroup G) (tau : MulAut M)
    (hsquare : ∀ l : M, (tau l).val=(MulAut.conj y*f) l.val)
    (hdefect : orderedNorm f y r∈M)
    (hLangPower : Function.Surjective (fun u : M => u⁻¹*(tau^r) u))
    (hLangRoot : Function.Surjective (fun u : G => u⁻¹*f u)) :
    ∃ (l : M) (u : G),
      orderedNorm (MulAut.conj y*f) l.val r=(orderedNorm f y r)⁻¹ ∧
      orderedNorm f (l.val*y) r=1 ∧ F (l.val*y)=l.val*y ∧
      (element G (l.val*y) f)^r=element G 1 F ∧ F u=u ∧
      u*(f u)⁻¹=l.val*y ∧
      element G u 1*element G 1 f*(element G u 1)⁻¹=element G (l.val*y) f ∧
      MulAut.conj u*f*(MulAut.conj u)⁻¹=MulAut.conj (l.val*y)*f := by
  obtain ⟨l,hl,hn⟩ := exists_subgroup_adjustment f r y M tau hsquare hdefect hLangPower
  obtain ⟨u,hu,he,hconj⟩ := rational_conjugator f F r hroot (l.val*y) hn hLangRoot
  refine ⟨l,u,hl,hn,norm_one_fixed f F r hroot (l.val*y) hn,
    (power_eq_iff_norm_one G f F r hroot (l.val*y)).mpr hn,hu,he,?_,hconj⟩
  rw [conjugate_element,he]

end Feit.SubgroupNormAdjustmentR7
