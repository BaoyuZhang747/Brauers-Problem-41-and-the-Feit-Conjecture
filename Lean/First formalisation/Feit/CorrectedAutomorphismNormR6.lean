import Feit.MatrixFrobeniusNormalizedRestrictionR6

/-! Ordered, noncommutative correction defects for actual automorphisms.
No norm solvability, normalizer membership or connectedness is assumed. -/
noncomputable section
namespace Feit.CorrectedAutomorphismNormR6
variable {G : Type*} [Group G]

def orderedNorm (f : MulAut G) (y : G) : ℕ → G
  | 0 => 1
  | r+1 => y*f (orderedNorm f y r)

theorem orderedNorm_zero (f : MulAut G) (y : G) : orderedNorm f y 0=1 := rfl

theorem orderedNorm_succ (f : MulAut G) (y : G) (r : ℕ) :
    orderedNorm f y (r+1)=y*f (orderedNorm f y r) := rfl

theorem orderedNorm_succ_right (f : MulAut G) (y : G) (r : ℕ) :
    orderedNorm f y (r+1)=orderedNorm f y r*(f^r) y := by
  induction r with
  | zero => simp [orderedNorm]
  | succ r ih =>
    rw [orderedNorm_succ,ih,map_mul,←mul_assoc]
    change orderedNorm f y (r+1)*f ((f^r) y)=_
    rw [pow_succ']
    rw [ih]
    rfl

theorem orderedNorm_list (f : MulAut G) (y : G) (r : ℕ) :
    orderedNorm f y r=((List.range r).map (fun j => (f^j) y)).prod := by
  induction r with
  | zero => rfl
  | succ r ih => rw [orderedNorm_succ_right,List.prod_range_succ,ih]

theorem corrected_power (f : MulAut G) (y : G) (r : ℕ) :
    (MulAut.conj y*f)^r=MulAut.conj (orderedNorm f y r)*f^r := by
  induction r with
  | zero => simp [orderedNorm]
  | succ r ih =>
    rw [pow_succ',ih]
    apply MulEquiv.ext
    intro g
    change y*f (orderedNorm f y r*((f^r) g)*(orderedNorm f y r)⁻¹)*y⁻¹=
      orderedNorm f y (r+1)*((f^(r+1)) g)*(orderedNorm f y (r+1))⁻¹
    rw [orderedNorm_succ,map_mul,map_mul,map_inv,pow_succ']
    change y*(f (orderedNorm f y r)*f ((f^r) g)*(f (orderedNorm f y r))⁻¹)*y⁻¹=
      (y*f (orderedNorm f y r))*f ((f^r) g)*(y*f (orderedNorm f y r))⁻¹
    group

theorem corrected_power_root (f F : MulAut G) (r : ℕ) (hroot : f^r=F) (y : G) :
    (MulAut.conj y*f)^r=MulAut.conj (orderedNorm f y r)*F := by
  rw [corrected_power,hroot]

theorem map_orderedNorm (a f : MulAut G) (hc : Commute a f) (y : G) (r : ℕ) :
    a (orderedNorm f y r)=orderedNorm f (a y) r := by
  induction r with
  | zero => exact map_one a
  | succ r ih =>
    rw [orderedNorm_succ,orderedNorm_succ,map_mul]
    have hh : a (f (orderedNorm f y r))=f (a (orderedNorm f y r)) :=
      congrArg (fun b : MulAut G => b (orderedNorm f y r)) hc.eq
    rw [hh,ih]

theorem root_norm_fixed (f F : MulAut G) (r : ℕ) (hroot : f^r=F)
    (y : G) (hy : F y=y) : F (orderedNorm f y r)=orderedNorm f y r := by
  have hc : Commute F f := by
    rw [←hroot]
    exact (Commute.refl f).pow_left r
  rw [map_orderedNorm F f hc,hy]

theorem corrected_norm_fixed (f F : MulAut G) (r : ℕ) (hroot : f^r=F)
    (y : G) (hy : F y=y) : (MulAut.conj y*f) (orderedNorm f y r)=orderedNorm f y r := by
  change y*f (orderedNorm f y r)*y⁻¹=orderedNorm f y r
  rw [←orderedNorm_succ,orderedNorm_succ_right,hroot,hy]
  group

theorem norm_coboundary (f : MulAut G) (y t : G) (r : ℕ) :
    orderedNorm f (t*y*(f t)⁻¹) r=t*orderedNorm f y r*((f^r) t)⁻¹ := by
  induction r with
  | zero => simp [orderedNorm]
  | succ r ih =>
    rw [orderedNorm_succ,ih,map_mul,map_mul,map_inv,orderedNorm_succ,pow_succ']
    change t*y*(f t)⁻¹*(f t*f (orderedNorm f y r)*(f ((f^r) t))⁻¹)=
      t*(y*f (orderedNorm f y r))*(f ((f^r) t))⁻¹
    group

theorem norm_coboundary_root (f F : MulAut G) (r : ℕ) (hroot : f^r=F)
    (y t : G) :
    orderedNorm f (t*y*(f t)⁻¹) r=t*orderedNorm f y r*(F t)⁻¹ := by
  rw [norm_coboundary,hroot]

end Feit.CorrectedAutomorphismNormR6
