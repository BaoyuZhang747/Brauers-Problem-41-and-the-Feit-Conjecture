import Feit.SubgroupNormAdjustmentR7

/-! Derive the D5 ordered defect in the SAME rational Levi. K is the actual
subgroup preserving the original geometric Levi and its rational series.
The exact inner-series-normalizer identity is the precise dual-normalizer
source input. The chosen lift belongs to K; no norm membership or corrected
root is assumed. This does not construct that original lift or geometric K. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalNormDefectR49
open CorrectedAutomorphismNormR6

theorem finite_root_period
    {G S : Type*} [Group G] [Group S]
    (F f : MulAut G) (r : ℕ) (hroot : f^r=F)
    (e : S →* G) (he : Function.Injective e)
    (hfixed : ∀ s : S, F (e s)=e s)
    (phi : MulAut S) (hphi : ∀ s : S, e (phi s)=f (e s)) :
    phi^r=1 := by
  have hp (k : ℕ) (s : S) : e ((phi^k) s)=(f^k) (e s) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',pow_succ']
      change e (phi ((phi^k) s))=f ((f^k) (e s))
      rw [hphi,ih]
  apply MulEquiv.ext
  intro s
  apply he
  rw [hp,hroot]
  exact hfixed s

theorem original_norm_in_Levi
    {G S : Type*} [Group G] [Group S]
    (F f : MulAut G) (r : ℕ) (hroot : f^r=F)
    (e : S →* G) (he : Function.Injective e)
    (hfixed : ∀ s : S, F (e s)=e s)
    (phi : MulAut S) (hphi : ∀ s : S, e (phi s)=f (e s))
    (M : Subgroup S) (L : Subgroup G)
    (hLevi : ∀ s : S, e s∈L ↔ s∈M)
    (K : Subgroup (MulAut S))
    (hinner : ∀ n : S, MulAut.conj n∈K ↔ n∈M)
    (y : S) (hlift : MulAut.conj y*phi∈K) :
    orderedNorm phi y r∈M ∧
      e (orderedNorm phi y r)=orderedNorm f (e y) r ∧
      orderedNorm f (e y) r∈L := by
  have hp := finite_root_period F f r hroot e he hfixed phi hphi
  have hk := K.pow_mem hlift r
  rw [corrected_power,hp,mul_one] at hk
  have hm := (hinner (orderedNorm phi y r)).mp hk
  have hn := SubgroupNormAdjustmentR7.map_norm e phi f hphi y r
  refine ⟨hm,hn,?_⟩
  rw [←hn]
  exact (hLevi (orderedNorm phi y r)).mpr hm

#check finite_root_period
#check original_norm_in_Levi
end Feit.EvenDOriginalNormDefectR49
