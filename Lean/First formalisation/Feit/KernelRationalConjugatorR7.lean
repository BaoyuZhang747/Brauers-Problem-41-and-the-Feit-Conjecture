import Feit.SubgroupNormAdjustmentR7
import Feit.LangDeterminantKernelR6

/-! A determinant-one rational conjugator is derived from actual fixed
quotient lifts, retaining the original root and the full semidirect equation. -/
noncomputable section
namespace Feit.KernelRationalConjugatorR7
open CorrectedAutomorphismNormR6 OrderedNormLeftAdjustmentR7 SemidirectFrobeniusRootR7
variable {G D : Type*} [Group G] [Group D]

theorem rational_kernel_conjugator (f F : MulAut G) (r : ℕ) (hroot : f^r=F)
    (delta : G →* D) (fd : MulAut D) (hcomm : ∀ g,delta (f g)=fd (delta g))
    (hfixed : ∀ b : D,fd b=b → ∃ c : G,f c=c ∧ delta c=b)
    (hLang : Function.Surjective (fun v : G => v⁻¹*f v))
    (x : G) (hx : orderedNorm f x r=1) (hd : delta x=1) :
    ∃ u : G, delta u=1 ∧ F u=u ∧ u*(f u)⁻¹=x ∧
      element G u 1*element G 1 f*(element G u 1)⁻¹=element G x f := by
  obtain ⟨v,hvdet,hv⟩ := LangDeterminantKernelR6.exists_kernel_solution
    f fd delta hcomm hLang hfixed x hd
  have hu : v⁻¹*(f (v⁻¹))⁻¹=x := by simpa only [map_inv,inv_inv] using hv
  refine ⟨v⁻¹,?_,right_lang_fixed f F r hroot x v⁻¹ hx hu,hu,?_⟩
  · rw [map_inv,hvdet,inv_one]
  · rw [conjugate_element,hu]

theorem rational_kernel_left_adjustment (f F : MulAut G) (r : ℕ) (hroot : f^r=F)
    (delta : G →* D) (fd : MulAut D) (hcomm : ∀ g,delta (f g)=fd (delta g))
    (hfixed : ∀ b : D,fd b=b → ∃ c : G,f c=c ∧ delta c=b)
    (hLangRoot : Function.Surjective (fun v : G => v⁻¹*f v))
    (y : G) (hy : delta y=1) (M : Subgroup G) (hM : M≤delta.ker) (tau : MulAut M)
    (hsquare : ∀ l : M,(tau l).val=(MulAut.conj y*f) l.val)
    (hdefect : orderedNorm f y r∈M)
    (hLangPower : Function.Surjective (fun v : M => v⁻¹*(tau^r) v)) :
    ∃ (l : M) (u : G),orderedNorm f (l.val*y) r=1 ∧ delta (l.val*y)=1 ∧
      F (l.val*y)=l.val*y ∧ delta u=1 ∧ F u=u ∧ u*(f u)⁻¹=l.val*y ∧
      (element G (l.val*y) f)^r=element G 1 F ∧
      element G u 1*element G 1 f*(element G u 1)⁻¹=element G (l.val*y) f := by
  obtain ⟨l,_,hn⟩ := SubgroupNormAdjustmentR7.exists_subgroup_adjustment
    f r y M tau hsquare hdefect hLangPower
  have hl : delta l.val=1 := hM l.property
  have hdet : delta (l.val*y)=1 := by rw [map_mul,hl,hy,mul_one]
  obtain ⟨u,hu,huF,hux,hc⟩ := rational_kernel_conjugator
    f F r hroot delta fd hcomm hfixed hLangRoot (l.val*y) hn hdet
  exact ⟨l,u,hn,hdet,norm_one_fixed f F r hroot (l.val*y) hn,hu,huF,hux,
    (power_eq_iff_norm_one G f F r hroot (l.val*y)).mpr hn,hc⟩

end Feit.KernelRationalConjugatorR7
