import Feit.ProjectiveCorrectedWordDefectsR7

/-! Full scalar word defects lie in the genuine projective centralizer;
determinant covariance derives their determinant-one condition. All matrix
products are retained, not just the induced inner automorphism. -/
noncomputable section
namespace Feit.ProjectiveCorrectedWordSpecialR7
open Matrix CorrectedAutomorphismNormR6 ProjectiveCorrectedWordDefectsR7
open ProjectiveSourceNormDefectR7 FullProjectiveCentralizerR6
variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]

theorem mem_of_scalar (s d : GeneralLinearGroup I L) (c : Lˣ)
    (hc : d*s*d⁻¹=GeneralLinearGroup.scalar I c*s) :
    d∈fullCentralizer L I s := by
  apply (mem_fullCentralizer_iff L I s d).mpr
  refine ⟨c,?_⟩
  have hh := congrArg (fun x : GeneralLinearGroup I L => x*d) hc
  simpa only [inv_mul_cancel_right] using hh

theorem commutator_mem (f g : MulAut (GeneralLinearGroup I L))
    (sigma rho : MulAut Lˣ)
    (hf : ∀ c,f (GeneralLinearGroup.scalar I c)=GeneralLinearGroup.scalar I (sigma c))
    (hg : ∀ c,g (GeneralLinearGroup.scalar I c)=GeneralLinearGroup.scalar I (rho c))
    (hcomm : Commute f g) (s y z : GeneralLinearGroup I L) (a b : Lˣ)
    (hy : (MulAut.conj y*f) s=GeneralLinearGroup.scalar I a*s)
    (hz : (MulAut.conj z*g) s=GeneralLinearGroup.scalar I b*s) :
    y*f z*(z*g y)⁻¹∈fullCentralizer L I s :=
  mem_of_scalar I L s _ _ (commutator_scalar I L f g sigma rho hf hg hcomm s y z a b hy hz)

theorem commutator_det (f g : MulAut (GeneralLinearGroup I L))
    (sigma rho : MulAut Lˣ)
    (hf : ∀ x,GeneralLinearGroup.det (f x)=sigma (GeneralLinearGroup.det x))
    (hg : ∀ x,GeneralLinearGroup.det (g x)=rho (GeneralLinearGroup.det x))
    (y z : SpecialLinearGroup I L) :
    GeneralLinearGroup.det (SpecialLinearGroup.toGL y*f (SpecialLinearGroup.toGL z)*
      (SpecialLinearGroup.toGL z*g (SpecialLinearGroup.toGL y))⁻¹)=1 := by
  have hy : GeneralLinearGroup.det (SpecialLinearGroup.toGL y)=1 := Units.ext y.property
  have hz : GeneralLinearGroup.det (SpecialLinearGroup.toGL z)=1 := Units.ext z.property
  simp only [map_mul,map_inv,hf,hg,hy,hz,map_one,mul_one,inv_one]

theorem power_compare_mem (f g F : MulAut (GeneralLinearGroup I L))
    (sigma : MulAut Lˣ)
    (hf : ∀ c,f (GeneralLinearGroup.scalar I c)=GeneralLinearGroup.scalar I (sigma c))
    (s y z : GeneralLinearGroup I L) (a b : Lˣ) (r : ℕ)
    (hroot : f^r=g*F) (hfixed : F s=s)
    (hy : (MulAut.conj y*f) s=GeneralLinearGroup.scalar I a*s)
    (hz : (MulAut.conj z*g) s=GeneralLinearGroup.scalar I b*s) :
    orderedNorm f y r*z⁻¹∈fullCentralizer L I s :=
  mem_of_scalar I L s _ _ (power_compare_scalar I L f g F sigma hf s y z a b r hroot hfixed hy hz)

theorem power_compare_det (f : MulAut (GeneralLinearGroup I L))
    (sigma : MulAut Lˣ)
    (hf : ∀ x,GeneralLinearGroup.det (f x)=sigma (GeneralLinearGroup.det x))
    (y z : SpecialLinearGroup I L) (r : ℕ) :
    GeneralLinearGroup.det (orderedNorm f (SpecialLinearGroup.toGL y) r*(SpecialLinearGroup.toGL z)⁻¹)=1 := by
  have hy : GeneralLinearGroup.det (SpecialLinearGroup.toGL y)=1 := Units.ext y.property
  rw [map_mul,map_inv,norm_det_one I L f sigma hf (SpecialLinearGroup.toGL y) hy r]
  have hz : GeneralLinearGroup.det (SpecialLinearGroup.toGL z)=1 := Units.ext z.property
  rw [hz,inv_one,mul_one]

end Feit.ProjectiveCorrectedWordSpecialR7
