import Feit.B3LinearOriginalProjectorR46

/-! The prescribed field permutation on the original B3 linear ranges.
Commutation with the twelve HL operators is deduced from its commutation
with T1,T2,J and the same six-word/two-coset dictionary. The original
commutant equivalence then transports the derived primitive projector to
its literal range. No abstract replacement extension or irreducible-range
premise is supplied. Absolute/base-change and character-field identification
are separate original-source obligations. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalFieldRangesR46
open Representation B3LinearCrossedOperatorsR46 B3LinearOriginalProjectorR46
open B3LinearSignProjectorsR46 HeckeBlockCorrectionR14

section Commutation
variable {K A R : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
  [Ring R] [Algebra K R] (sigma : A →ₐ[K] R) (phi : Rˣ) (a b j : Aˣ)
  (ha : Commute phi (Units.map sigma.toMonoidHom a))
  (hb : Commute phi (Units.map sigma.toMonoidHom b))
  (hj : Commute phi (Units.map sigma.toMonoidHom j))

include ha hb in
theorem field_commutes_word (k : Fin 6) :
    Commute phi.val (sigma (word (a : A) (b : A) k)) := by
  have hA : Commute phi.val (sigma (a : A)) :=
    congrArg (fun u : Rˣ => (u : R)) ha.eq
  have hB : Commute phi.val (sigma (b : A)) :=
    congrArg (fun u : Rˣ => (u : R)) hb.eq
  fin_cases k
  · simpa [word] using (Commute.one_right phi.val)
  · simpa [word] using hA
  · simpa [word] using hB
  · simpa [word] using hA.mul_right hB
  · simpa [word] using hB.mul_right hA
  · simpa [word] using (hA.mul_right hB).mul_right hA

include ha hb hj in
theorem field_commutes_corrected :
    Commute phi.val (sigma ((B3LinearCrossedOperatorsR46.corrected a b j : Aˣ) : A)) := by
  have h := B3LinearCrossedOperatorsR46.field_commutes
    (Units.map sigma.toMonoidHom a) (Units.map sigma.toMonoidHom b)
    (Units.map sigma.toMonoidHom j) phi ha hb hj
  have hm : Units.map sigma.toMonoidHom (B3LinearCrossedOperatorsR46.corrected a b j) =
      B3LinearCrossedOperatorsR46.corrected (Units.map sigma.toMonoidHom a)
        (Units.map sigma.toMonoidHom b) (Units.map sigma.toMonoidHom j) := by
    simp only [B3LinearCrossedOperatorsR46.corrected,longest,map_mul,map_inv]
  rw [← hm] at h
  exact congrArg (fun u : Rˣ => (u : R)) h.eq

variable {n : Type*} [Fintype n] [DecidableEq n] (eta : Matrix n n K →ₐ[K] A)
  (hwords : ∀ M : Matrix n n K, ∃ coeff : Fin 6 → K,
    eta M = ∑ k, coeff k • word (a : A) (b : A) k)
  (hspan : ∀ x : A, ∃ M N : Matrix n n K,
    x = eta M + eta N * ((B3LinearCrossedOperatorsR46.corrected a b j : Aˣ) : A))

include ha hb hwords in
theorem field_commutes_matrix (M : Matrix n n K) : Commute phi.val (sigma (eta M)) := by
  obtain ⟨coeff,hcoeff⟩ := hwords M
  rw [hcoeff,map_sum]
  simp only [map_smul]
  exact Commute.sum_right Finset.univ _ _ (fun k _ =>
    (field_commutes_word sigma phi a b ha hb k).smul_right (coeff k))

include ha hb hj hwords hspan in
theorem field_commutes_algebra (x : A) : Commute phi.val (sigma x) := by
  obtain ⟨M,N,hx⟩ := hspan x
  rw [hx,map_add,map_mul]
  exact (field_commutes_matrix sigma phi a b ha hb eta hwords M).add_right
    ((field_commutes_matrix sigma phi a b ha hb eta hwords N).mul_right
      (field_commutes_corrected sigma phi a b j ha hb hj))

end Commutation

section OriginalRange
variable {K A G V n Tab : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
  [Group G] [Finite G] [NeZero (Nat.card G : K)] [AddCommGroup V] [Module K V]
  [Fintype n] [DecidableEq n]
  (rho : Representation K G V) (alpha : A ≃ₐ[K] IntertwiningMap rho rho)
  (phi : (Module.End K V)ˣ) (a b j : Aˣ)
  (ha : Commute phi (actingUnit rho alpha.toAlgHom a))
  (hb : Commute phi (actingUnit rho alpha.toAlgHom b))
  (hj : Commute phi (actingUnit rho alpha.toAlgHom j))
  (eta : Matrix n n K →ₐ[K] A)
  (hwords : ∀ M : Matrix n n K, ∃ coeff : Fin 6 → K,
    eta M = ∑ k, coeff k • word (a : A) (b : A) k)
  (hspan : ∀ x : A, ∃ M N : Matrix n n K,
    x = eta M + eta N * ((B3LinearCrossedOperatorsR46.corrected a b j : Aˣ) : A))

include ha hb hj hwords hspan in
theorem original_commutant_fixed (x : IntertwiningMap rho rho) :
    Commute phi.val x.toLinearMap := by
  obtain ⟨y,rfl⟩ := alpha.surjective x
  exact field_commutes_algebra (actionMap rho alpha.toAlgHom) phi a b j ha hb hj
    eta hwords hspan y

variable (psi : MulAut G)
  (hcov : ∀ g, phi.val * rho g * phi.inv = rho (psi g))
  (hpow : phi ^ orderOf psi = 1)
  (i : n) (shape : Fin 3) (q : K) (hq : q ≠ 0)
  (hbraid : a*b*a=b*a*b) (hja : j*a=b*j) (hjb : j*b=a*j)
  (basis : Module.Basis Tab K V) (labels : Tab → Equiv.Perm (Fin 3))
  (hMurphy : ∀ s k, actionMap rho alpha.toAlgHom (B3LinearA2FullTwistR46.murphy (a : A) (b : A) k) (basis s) =
    q ^ ((k.val : ℤ) + B3LinearA2FullTwistR46.content shape (labels s k)) • basis s)
  (hJ : (j : A) ^ 2 = q ^ 6 • (1 : A))
  (t : K) (ht : t ≠ 0) (htq : t ^ 2 = q ^ residualExponent shape)
  (hind : ∀ M N : Matrix n n K,
    eta M + eta N * ((B3LinearCrossedOperatorsR46.corrected a b j : Aˣ) : A) = 0 → M=0 ∧ N=0)

include hbraid hja hjb hq hMurphy hJ htq hind in
theorem original_range_extension_irreducible :
    IsIrreducible (CommutantRangeExtensionR18.extension rho phi
      (original_commutant_fixed rho alpha phi a b j ha hb hj eta hwords hspan)
      psi hcov hpow
      (alpha (originalProjector eta i
        (normalized (B3LinearCrossedOperatorsR46.corrected a b j) t ht)))) := by
  have hinj : Function.Injective (actionMap rho alpha.toAlgHom) := by
    intro x y h
    apply alpha.injective
    ext v
    exact LinearMap.congr_fun h v
  have hp := original_projector_primitive eta i shape q hq a b j hbraid hja hjb hwords
    (actionMap rho alpha.toAlgHom) hinj basis labels hMurphy hJ t ht htq hspan hind
  exact CommutantRangeExtensionR18.primitive_extension_irreducible rho phi
    (original_commutant_fixed rho alpha phi a b j ha hb hj eta hwords hspan)
    psi hcov hpow alpha.toRingEquiv _ hp

end OriginalRange
end Feit.B3LinearOriginalFieldRangesR46
