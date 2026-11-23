import Feit.CorrectedAutomorphismConjugacyR6

/-! Left multiplication removes the full ordered defect. All equations are
in the actual group, before applying the possibly nonfaithful inner action. -/
noncomputable section
namespace Feit.OrderedNormLeftAdjustmentR7
open CorrectedAutomorphismNormR6 CorrectedAutomorphismConjugacyR6
variable {G : Type*} [Group G]

theorem norm_one (f : MulAut G) (r : ℕ) : orderedNorm f 1 r=1 := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [orderedNorm_succ,ih,map_one,mul_one]

theorem norm_lang (f : MulAut G) (r : ℕ) (u : G) :
    orderedNorm f (u⁻¹*f u) r=u⁻¹*(f^r) u := by
  have h := norm_coboundary f 1 u⁻¹ r
  simpa only [mul_one,map_inv,inv_inv,norm_one] using h

theorem norm_surjective (f : MulAut G) (r : ℕ)
    (hLang : Function.Surjective (fun u : G => u⁻¹*(f^r) u)) :
    Function.Surjective (fun l : G => orderedNorm f l r) := by
  intro a
  obtain ⟨u,hu⟩ := hLang a
  exact ⟨u⁻¹*f u,(norm_lang f r u).trans hu⟩

theorem norm_left_correction (f : MulAut G) (y l : G) (r : ℕ) :
    orderedNorm f (l*y) r=orderedNorm (MulAut.conj y*f) l r*orderedNorm f y r := by
  induction r with
  | zero => simp only [orderedNorm_zero,mul_one]
  | succ r ih =>
    rw [orderedNorm_succ,ih,map_mul,orderedNorm_succ,orderedNorm_succ]
    change (l*y)*(f (orderedNorm (MulAut.conj y*f) l r)*f (orderedNorm f y r))=
      (l*(y*f (orderedNorm (MulAut.conj y*f) l r)*y⁻¹))*(y*f (orderedNorm f y r))
    group

theorem left_norm_cancellation (f : MulAut G) (y l : G) (r : ℕ)
    (hl : orderedNorm (MulAut.conj y*f) l r=(orderedNorm f y r)⁻¹) :
    orderedNorm f (l*y) r=1 := by
  rw [norm_left_correction,hl,inv_mul_cancel]

theorem exists_left_norm_cancellation (f : MulAut G) (y : G) (r : ℕ)
    (hLang : Function.Surjective (fun u : G => u⁻¹*((MulAut.conj y*f)^r) u)) :
    ∃ l : G, orderedNorm (MulAut.conj y*f) l r=(orderedNorm f y r)⁻¹ ∧
      orderedNorm f (l*y) r=1 := by
  obtain ⟨l,hl⟩ := norm_surjective (MulAut.conj y*f) r hLang (orderedNorm f y r)⁻¹
  exact ⟨l,hl,left_norm_cancellation f y l r hl⟩

theorem norm_one_fixed (f F : MulAut G) (r : ℕ) (hroot : f^r=F)
    (x : G) (hx : orderedNorm f x r=1) : F x=x := by
  have h := orderedNorm_succ_right f x r
  rw [orderedNorm_succ,hx,map_one,mul_one,one_mul,hroot] at h
  exact h.symm

theorem right_lang_exists (f : MulAut G)
    (hLang : Function.Surjective (fun u : G => u⁻¹*f u)) (x : G) :
    ∃ u : G, u*(f u)⁻¹=x := by
  obtain ⟨v,hv⟩ := hLang x
  refine ⟨v⁻¹,?_⟩
  simpa only [map_inv,inv_inv] using hv

theorem right_lang_fixed (f F : MulAut G) (r : ℕ) (hroot : f^r=F)
    (x u : G) (hx : orderedNorm f x r=1) (hu : u*(f u)⁻¹=x) : F u=u := by
  have h := norm_coboundary_root f F r hroot 1 u
  rw [mul_one,hu,hx,norm_one,mul_one] at h
  have h' : u=F u := (mul_inv_eq_one.mp h.symm)
  exact h'.symm

theorem rational_conjugator (f F : MulAut G) (r : ℕ) (hroot : f^r=F)
    (x : G) (hx : orderedNorm f x r=1)
    (hLang : Function.Surjective (fun u : G => u⁻¹*f u)) :
    ∃ u : G, F u=u ∧ u*(f u)⁻¹=x ∧
      MulAut.conj u*f*(MulAut.conj u)⁻¹=MulAut.conj x*f := by
  obtain ⟨u,hu⟩ := right_lang_exists f hLang x
  refine ⟨u,right_lang_fixed f F r hroot x u hx hu,hu,?_⟩
  have h := conjugate_corrected f 1 u
  simpa only [map_one,mul_one,one_mul,hu] using h

end Feit.OrderedNormLeftAdjustmentR7
