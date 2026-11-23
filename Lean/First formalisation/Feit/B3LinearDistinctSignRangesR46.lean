import Feit.B3LinearAbsoluteRangesR46

/-! The two original sign ranges are genuinely nonisomorphic.
Orthogonality alone is insufficient. The SAME central normalized operator
has opposite eigenvalues on the two ranges, so every cross-corner in the
FULL original commutant vanishes. A literal range intertwiner extends to
that commutant, hence is zero. No distinctness or character count is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearDistinctSignRangesR46
open Representation B3LinearSignProjectorsR46

variable {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]

theorem projector_times_normalized (e c : A) (hc : c*c=1) :
    projector (K := K) e c * c = projector (K := K) e c := by
  rw [projector,smul_mul_assoc,add_mul,mul_assoc,hc,mul_one,add_comm]

theorem normalized_times_negative (e c : A) (hc : c*c=1) (hec : Commute e c) :
    c * projector (K := K) e (-c) = -projector (K := K) e (-c) := by
  have hh := normalized_times_projector (K := K) e (-c) (by simpa using hc) hec.neg_right
  rw [neg_mul] at hh
  exact neg_eq_iff_eq_neg.mp hh

theorem sign_cross_zero (e c x : A) (hc : c*c=1)
    (hec : Commute e c) (hxc : Commute x c) :
    projector (K := K) e c * x * projector (K := K) e (-c) = 0 := by
  let z := projector (K := K) e c * x * projector (K := K) e (-c)
  have hz : z = -z := by
    calc
      _ = (projector (K := K) e c * c) * x * projector (K := K) e (-c) := by
        rw [projector_times_normalized e c hc]
      _ = projector (K := K) e c * (c*x) * projector (K := K) e (-c) := by
        simp only [mul_assoc]
      _ = projector (K := K) e c * (x*c) * projector (K := K) e (-c) := by rw [hxc.eq]
      _ = projector (K := K) e c * x * (c * projector (K := K) e (-c)) := by
        simp only [mul_assoc]
      _ = -z := by rw [normalized_times_negative e c hc hec,mul_neg]
  have hsum : z+z=0 := by nth_rw 1 [hz]; exact neg_add_cancel z
  have hs : (2 : K) • z = 0 := by simpa only [two_smul] using hsum
  exact (smul_eq_zero.mp hs).resolve_left (by norm_num)

section MatrixFactor
variable {n : Type*} [Fintype n] [DecidableEq n]
  (eta : Matrix n n K →ₐ[K] A) (c : A)
  (hcomm : ∀ M, Commute (eta M) c)
  (hspan : ∀ x : A, ∃ M N : Matrix n n K, x=eta M+eta N*c)

include hcomm hspan in
theorem normalized_commutes_all (x : A) : Commute x c := by
  obtain ⟨M,N,rfl⟩ := hspan x
  exact (hcomm M).add_left ((hcomm N).mul_left (Commute.refl c))

include hcomm hspan in
theorem original_sign_cross_zero (i : n) (hc : c*c=1) (x : A) :
    originalProjector eta i c * x * originalProjector eta i (-c) = 0 :=
  sign_cross_zero _ c x hc (hcomm _) (normalized_commutes_all eta c hcomm hspan x)

end MatrixFactor

section LiteralRanges
variable {G V : Type*} [Group G] [AddCommGroup V] [Module K V]
  (rho : Representation K G V)

private def liftRange (e d : IntertwiningMap rho rho)
    (f : IntertwiningMap e.range.toRepresentation d.range.toRepresentation) :
    IntertwiningMap rho rho where
  toLinearMap := (LinearMap.range d.toLinearMap).subtype.comp
    (f.toLinearMap.comp e.toLinearMap.rangeRestrict)
  isIntertwining' g := by
    ext x
    change (f (e.toLinearMap.rangeRestrict (rho g x)) : V) =
      rho g (f (e.toLinearMap.rangeRestrict x) : V)
    have he : e.toLinearMap.rangeRestrict (rho g x) =
        e.range.toRepresentation g (e.toLinearMap.rangeRestrict x) := by
      apply Subtype.ext
      exact LinearMap.congr_fun (e.isIntertwining' g) x
    rw [he]
    exact congrArg Subtype.val (LinearMap.congr_fun (f.isIntertwining' g) (e.toLinearMap.rangeRestrict x))

private theorem range_intertwiner_zero (e d : IntertwiningMap rho rho)
    (he : IsIdempotentElem e) (hd : IsIdempotentElem d)
    (hcross : ∀ x : IntertwiningMap rho rho, d*x*e=0)
    (f : IntertwiningMap e.range.toRepresentation d.range.toRepresentation) : f=0 := by
  have hz := hcross (liftRange rho e d f)
  have hfix (x : LinearMap.range e.toLinearMap) : e (x : V) = (x : V) := by
    obtain ⟨v,hv⟩ := x.property
    rw [←hv]
    exact congrArg (fun y : IntertwiningMap rho rho => y v) he.eq
  have hfixd (x : LinearMap.range d.toLinearMap) : d (x : V) = (x : V) := by
    obtain ⟨v,hv⟩ := x.property
    rw [←hv]
    exact congrArg (fun y : IntertwiningMap rho rho => y v) hd.eq
  ext x
  have hh := congrArg (fun y : IntertwiningMap rho rho => y (x : V)) hz
  change d (f (e.toLinearMap.rangeRestrict (e (x : V))) : V) = 0 at hh
  have hx : e.toLinearMap.rangeRestrict (e (x : V)) = x := by
    apply Subtype.ext
    change e (e (x : V)) = (x : V)
    exact (congrArg (fun v : V => e v) (hfix x)).trans (hfix x)
  rw [hx] at hh
  exact (hfixd (f x)).symm.trans hh

variable {n : Type*} [Fintype n] [DecidableEq n] [Finite G]
  (alpha : A ≃ₐ[K] IntertwiningMap rho rho)
  (eta : Matrix n n K →ₐ[K] A) (i : n) (c : A)
  (hc : c*c=1) (hcomm : ∀ M, Commute (eta M) c)
  (hspan : ∀ x : A, ∃ M N : Matrix n n K, x=eta M+eta N*c)
  (hind : ∀ M N : Matrix n n K, eta M+eta N*c=0 → M=0 ∧ N=0)

include hc hcomm hspan in
theorem original_sign_intertwiner_zero
    (f : IntertwiningMap (alpha (originalProjector eta i (-c))).range.toRepresentation
      (alpha (originalProjector eta i c)).range.toRepresentation) : f=0 := by
  have hminus : (-c)*(-c)=1 := by simpa using hc
  apply range_intertwiner_zero rho _ _
    ((originalProjector_idempotent eta i (-c) hminus (fun M => (hcomm M).neg_right)).map alpha)
    ((originalProjector_idempotent eta i c hc hcomm).map alpha)
  intro x
  obtain ⟨y,rfl⟩ := alpha.surjective x
  rw [←map_mul,←map_mul,original_sign_cross_zero eta c hcomm hspan i hc,map_zero]

include hc hcomm hspan hind in
theorem original_sign_ranges_not_equivalent :
    ¬ Nonempty (Representation.Equiv
      (alpha (originalProjector eta i (-c))).range.toRepresentation
      (alpha (originalProjector eta i c)).range.toRepresentation) := by
  rintro ⟨e⟩
  letI : Nontrivial ↥(alpha (originalProjector eta i c)).range.toSubmodule := by
    change Nontrivial (LinearMap.range (alpha (originalProjector eta i c)).toLinearMap)
    exact B3LinearAbsoluteRangesR46.literal_range_nontrivial rho alpha eta i c hind
  obtain ⟨y,hy⟩ := exists_ne (0 : ↥(alpha (originalProjector eta i c)).range.toSubmodule)
  obtain ⟨x,rfl⟩ := e.surjective y
  have hz := original_sign_intertwiner_zero rho alpha eta i c hc hcomm hspan e.toIntertwiningMap
  apply hy
  exact congrArg (fun f : IntertwiningMap _ _ => f x) hz

end LiteralRanges
end Feit.B3LinearDistinctSignRangesR46
