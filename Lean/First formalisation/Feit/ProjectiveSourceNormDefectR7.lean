import Feit.FullProjectiveCentralizerR6
import Feit.MatrixFrobeniusScalarTorusR6
import Feit.SubgroupNormAdjustmentR7

/-! Iteration of an actual scalar-stabilized matrix retains the full scalar
norm. The ordered correction defect therefore belongs to the genuine full
projective centralizer; no ordinary-centralizer membership is inferred. -/
noncomputable section
namespace Feit.ProjectiveSourceNormDefectR7
open Matrix CorrectedAutomorphismNormR6 FullProjectiveCentralizerR6
open MatrixFrobeniusScalarTorusR6
variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]

theorem scalar_orbit_power (a : MulAut (GeneralLinearGroup I L)) (sigma : MulAut Lˣ)
    (ha : ∀ c,a (GeneralLinearGroup.scalar I c)=GeneralLinearGroup.scalar I (sigma c))
    (s : GeneralLinearGroup I L) (z : Lˣ)
    (hs : a s=GeneralLinearGroup.scalar I z*s) (r : ℕ) :
    (a^r) s=GeneralLinearGroup.scalar I (orderedNorm sigma z r)*s := by
  induction r with
  | zero => simp [orderedNorm]
  | succ r ih =>
    rw [pow_succ']
    change a ((a^r) s)=_
    rw [ih,map_mul,ha,hs,←mul_assoc,←map_mul,
      mul_comm (sigma (orderedNorm sigma z r)) z,←orderedNorm_succ]

theorem norm_conjugates (f F : MulAut (GeneralLinearGroup I L))
    (sigma : MulAut Lˣ)
    (hscalar : ∀ c,f (GeneralLinearGroup.scalar I c)=GeneralLinearGroup.scalar I (sigma c))
    (r : ℕ) (hroot : f^r=F) (s y : GeneralLinearGroup I L) (z : Lˣ)
    (hfixed : F s=s)
    (hs : (MulAut.conj y*f) s=GeneralLinearGroup.scalar I z*s) :
    orderedNorm f y r*s*(orderedNorm f y r)⁻¹=
      GeneralLinearGroup.scalar I (orderedNorm sigma z r)*s := by
  have hscalar' : ∀ c,(MulAut.conj y*f) (GeneralLinearGroup.scalar I c)=
      GeneralLinearGroup.scalar I (sigma c) := by
    intro c
    change MulAut.conj y (f (GeneralLinearGroup.scalar I c))=_
    rw [hscalar,conjugation_scalar]
  have hp := scalar_orbit_power I L (MulAut.conj y*f) sigma hscalar' s z hs r
  rw [corrected_power_root f F r hroot y] at hp
  change orderedNorm f y r*F s*(orderedNorm f y r)⁻¹=_ at hp
  rwa [hfixed] at hp

theorem norm_twisted_commutes (f F : MulAut (GeneralLinearGroup I L))
    (sigma : MulAut Lˣ)
    (hscalar : ∀ c,f (GeneralLinearGroup.scalar I c)=GeneralLinearGroup.scalar I (sigma c))
    (r : ℕ) (hroot : f^r=F) (s y : GeneralLinearGroup I L) (z : Lˣ)
    (hfixed : F s=s)
    (hs : (MulAut.conj y*f) s=GeneralLinearGroup.scalar I z*s) :
    orderedNorm f y r*s=
      GeneralLinearGroup.scalar I (orderedNorm sigma z r)*s*orderedNorm f y r := by
  have hp := congrArg (fun g : GeneralLinearGroup I L => g*orderedNorm f y r)
    (norm_conjugates I L f F sigma hscalar r hroot s y z hfixed hs)
  simpa only [inv_mul_cancel_right] using hp

theorem norm_mem_full (f F : MulAut (GeneralLinearGroup I L))
    (sigma : MulAut Lˣ)
    (hscalar : ∀ c,f (GeneralLinearGroup.scalar I c)=GeneralLinearGroup.scalar I (sigma c))
    (r : ℕ) (hroot : f^r=F) (s y : GeneralLinearGroup I L) (z : Lˣ)
    (hfixed : F s=s)
    (hs : (MulAut.conj y*f) s=GeneralLinearGroup.scalar I z*s) :
    orderedNorm f y r∈fullCentralizer L I s :=
  (mem_fullCentralizer_iff L I s _).mpr
    ⟨orderedNorm sigma z r,norm_twisted_commutes I L f F sigma hscalar r hroot s y z hfixed hs⟩

theorem norm_det_one (f : MulAut (GeneralLinearGroup I L)) (sigma : MulAut Lˣ)
    (hdet : ∀ g,GeneralLinearGroup.det (f g)=sigma (GeneralLinearGroup.det g))
    (y : GeneralLinearGroup I L) (hy : GeneralLinearGroup.det y=1) (r : ℕ) :
    GeneralLinearGroup.det (orderedNorm f y r)=1 := by
  rw [SubgroupNormAdjustmentR7.map_norm GeneralLinearGroup.det f sigma hdet,hy]
  exact OrderedNormLeftAdjustmentR7.norm_one sigma r

end Feit.ProjectiveSourceNormDefectR7
