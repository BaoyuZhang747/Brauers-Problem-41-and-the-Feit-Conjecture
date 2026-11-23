import Feit.SubgroupNormAdjustmentR7
import Feit.LangInnerTwistSurjectivityR6

/-! The corrected power on an actual subgroup is the inner twist of its
restricted ambient Frobenius by the full ordered defect. Consequently the
ordinary subgroup Lang theorem supplies power Lang, with no new premise. -/
noncomputable section
namespace Feit.SubgroupPowerLangAdjustmentR7
open CorrectedAutomorphismNormR6 InnerTwistFixedCoordinatesR6
variable {G H : Type*} [Group G] [Group H]

theorem power_square (j : H→*G) (a : MulAut H) (b : MulAut G)
    (hs : ∀ x,j (a x)=b (j x)) (r : ℕ) (x : H) :
    j ((a^r) x)=(b^r) (j x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ',pow_succ']
    change j (a ((a^r) x))=b ((b^r) (j x))
    rw [hs,ih]

theorem corrected_power_restriction (f F : MulAut G) (r : ℕ) (hroot : f^r=F)
    (y : G) (M : Subgroup G) (tau FM : MulAut M)
    (hsquare : ∀ x : M,(tau x).val=(MulAut.conj y*f) x.val)
    (hF : ∀ x : M,(FM x).val=F x.val)
    (hdefect : orderedNorm f y r∈M) :
    tau^r=MulAut.conj (⟨orderedNorm f y r,hdefect⟩ : M)*FM := by
  apply MulEquiv.ext
  intro x
  apply Subtype.ext
  change M.subtype ((tau^r) x)=_
  rw [power_square M.subtype tau (MulAut.conj y*f) hsquare,
    corrected_power,hroot]
  change orderedNorm f y r*F x.val*(orderedNorm f y r)⁻¹=
    orderedNorm f y r*(FM x).val*(orderedNorm f y r)⁻¹
  rw [hF]

theorem power_lang (f F : MulAut G) (r : ℕ) (hroot : f^r=F)
    (y : G) (M : Subgroup G) (tau FM : MulAut M)
    (hsquare : ∀ x : M,(tau x).val=(MulAut.conj y*f) x.val)
    (hF : ∀ x : M,(FM x).val=F x.val)
    (hdefect : orderedNorm f y r∈M)
    (hLang : Function.Surjective (fun v : M => v⁻¹*FM v)) :
    Function.Surjective (fun v : M => v⁻¹*(tau^r) v) := by
  rw [corrected_power_restriction f F r hroot y M tau FM hsquare hF hdefect]
  exact LangInnerTwistSurjectivityR6.innerTwist_surjective FM
    (⟨orderedNorm f y r,hdefect⟩ : M) hLang

theorem exists_left_adjustment (f F : MulAut G) (r : ℕ) (hroot : f^r=F)
    (y : G) (M : Subgroup G) (tau FM : MulAut M)
    (hsquare : ∀ x : M,(tau x).val=(MulAut.conj y*f) x.val)
    (hF : ∀ x : M,(FM x).val=F x.val)
    (hdefect : orderedNorm f y r∈M)
    (hLang : Function.Surjective (fun v : M => v⁻¹*FM v)) :
    ∃ l : M,orderedNorm (MulAut.conj y*f) l.val r=(orderedNorm f y r)⁻¹ ∧
      orderedNorm f (l.val*y) r=1 :=
  SubgroupNormAdjustmentR7.exists_subgroup_adjustment f r y M tau hsquare hdefect
    (power_lang f F r hroot y M tau FM hsquare hF hdefect hLang)

end Feit.SubgroupPowerLangAdjustmentR7
