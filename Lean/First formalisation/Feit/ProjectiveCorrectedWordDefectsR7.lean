import Feit.ProjectiveSourceNormDefectR7
import Feit.SemidirectFrobeniusRootR7

/-! Literal scalar defects of corrected words. Products, commutators and power
comparisons retain their full matrix coordinate and scalar multiplier. No
series-normalizer, rationality or subgroup-membership premise is supplied. -/
noncomputable section
namespace Feit.ProjectiveCorrectedWordDefectsR7
open Matrix CorrectedAutomorphismNormR6 MatrixFrobeniusScalarTorusR6
open ProjectiveSourceNormDefectR7 SemidirectFrobeniusRootR7
variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]

theorem corrected_mul (f g : MulAut (GeneralLinearGroup I L))
    (y z : GeneralLinearGroup I L) :
    (MulAut.conj y*f)*(MulAut.conj z*g)=MulAut.conj (y*f z)*(f*g) := by
  apply MulEquiv.ext
  intro x
  change y*f (z*g x*z⁻¹)*y⁻¹=(y*f z)*f (g x)*(y*f z)⁻¹
  rw [map_mul,map_mul,map_inv]
  group

theorem same_word_scalar (f : MulAut (GeneralLinearGroup I L))
    (s y z : GeneralLinearGroup I L) (a b : Lˣ)
    (hy : (MulAut.conj y*f) s=GeneralLinearGroup.scalar I a*s)
    (hz : (MulAut.conj z*f) s=GeneralLinearGroup.scalar I b*s) :
    (y*z⁻¹)*s*(y*z⁻¹)⁻¹=GeneralLinearGroup.scalar I (b⁻¹*a)*s := by
  have hc : MulAut.conj (y*z⁻¹) ((MulAut.conj z*f) s)=(MulAut.conj y*f) s := by
    change (y*z⁻¹)*(z*f s*z⁻¹)*(y*z⁻¹)⁻¹=y*f s*y⁻¹
    group
  have hh := congrArg (MulAut.conj (y*z⁻¹)) hz
  rw [hc,hy,map_mul,conjugation_scalar] at hh
  change GeneralLinearGroup.scalar I a*s=GeneralLinearGroup.scalar I b*((y*z⁻¹)*s*(y*z⁻¹)⁻¹) at hh
  calc
    _=GeneralLinearGroup.scalar I b⁻¹*(GeneralLinearGroup.scalar I a*s) := by
      rw [hh]
      simp only [←mul_assoc,←map_mul,inv_mul_cancel,map_one,one_mul]
    _=_ := by rw [map_mul,mul_assoc]

theorem product_scalar (f g : MulAut (GeneralLinearGroup I L)) (sigma : MulAut Lˣ)
    (hf : ∀ c,f (GeneralLinearGroup.scalar I c)=GeneralLinearGroup.scalar I (sigma c))
    (s y z : GeneralLinearGroup I L) (a b : Lˣ)
    (hy : (MulAut.conj y*f) s=GeneralLinearGroup.scalar I a*s)
    (hz : (MulAut.conj z*g) s=GeneralLinearGroup.scalar I b*s) :
    (MulAut.conj (y*f z)*(f*g)) s=GeneralLinearGroup.scalar I (sigma b*a)*s := by
  rw [←corrected_mul]
  change (MulAut.conj y*f) ((MulAut.conj z*g) s)=_
  rw [hz,map_mul,hy]
  have hs : (MulAut.conj y*f) (GeneralLinearGroup.scalar I b)=GeneralLinearGroup.scalar I (sigma b) := by
    change MulAut.conj y (f (GeneralLinearGroup.scalar I b))=_
    rw [hf,conjugation_scalar]
  rw [hs,map_mul,mul_assoc]

theorem commutator_scalar (f g : MulAut (GeneralLinearGroup I L))
    (sigma rho : MulAut Lˣ)
    (hf : ∀ c,f (GeneralLinearGroup.scalar I c)=GeneralLinearGroup.scalar I (sigma c))
    (hg : ∀ c,g (GeneralLinearGroup.scalar I c)=GeneralLinearGroup.scalar I (rho c))
    (hcomm : Commute f g) (s y z : GeneralLinearGroup I L) (a b : Lˣ)
    (hy : (MulAut.conj y*f) s=GeneralLinearGroup.scalar I a*s)
    (hz : (MulAut.conj z*g) s=GeneralLinearGroup.scalar I b*s) :
    (y*f z*(z*g y)⁻¹)*s*(y*f z*(z*g y)⁻¹)⁻¹=
      GeneralLinearGroup.scalar I ((rho a*b)⁻¹*(sigma b*a))*s := by
  have h1 := product_scalar I L f g sigma hf s y z a b hy hz
  have h2 := product_scalar I L g f rho hg s z y b a hz hy
  rw [←hcomm.eq] at h2
  exact same_word_scalar I L (f*g) s (y*f z) (z*g y) _ _ h1 h2

theorem power_compare_scalar (f g F : MulAut (GeneralLinearGroup I L))
    (sigma : MulAut Lˣ)
    (hf : ∀ c,f (GeneralLinearGroup.scalar I c)=GeneralLinearGroup.scalar I (sigma c))
    (s y z : GeneralLinearGroup I L) (a b : Lˣ) (r : ℕ)
    (hroot : f^r=g*F) (hfixed : F s=s)
    (hy : (MulAut.conj y*f) s=GeneralLinearGroup.scalar I a*s)
    (hz : (MulAut.conj z*g) s=GeneralLinearGroup.scalar I b*s) :
    (orderedNorm f y r*z⁻¹)*s*(orderedNorm f y r*z⁻¹)⁻¹=
      GeneralLinearGroup.scalar I (b⁻¹*orderedNorm sigma a r)*s := by
  have hscalar : ∀ c,(MulAut.conj y*f) (GeneralLinearGroup.scalar I c)=GeneralLinearGroup.scalar I (sigma c) := by
    intro c
    change MulAut.conj y (f (GeneralLinearGroup.scalar I c))=_
    rw [hf,conjugation_scalar]
  have hp := scalar_orbit_power I L (MulAut.conj y*f) sigma hscalar s a hy r
  rw [corrected_power,hroot] at hp
  change orderedNorm f y r*g (F s)*(orderedNorm f y r)⁻¹=_ at hp
  rw [hfixed] at hp
  exact same_word_scalar I L g s (orderedNorm f y r) z _ _ hp hz

theorem envelope_commutator (f g : MulAut (GeneralLinearGroup I L))
    (hcomm : Commute f g) (y z : GeneralLinearGroup I L) :
    element _ y f*element _ z g*(element _ z g*element _ y f)⁻¹=
      element _ (y*f z*(z*g y)⁻¹) 1 := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply SemidirectProduct.ext
  · change y*f z=(y*f z*(z*g y)⁻¹)*(1:MulAut (GeneralLinearGroup I L)) (z*g y)
    change y*f z=(y*f z*(z*g y)⁻¹)*(z*g y)
    group
  · change f*g=1*(g*f)
    simpa only [one_mul] using hcomm.eq

end Feit.ProjectiveCorrectedWordDefectsR7
