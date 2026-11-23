import Feit.B3LinearDistinctCharactersR46

/-! The original diagonal operator exchanges the literal B3 sign ranges.
Its raw action fixes T1,T2 and negates J. The six-word matrix dictionary
then fixes the selected idempotent and negates the derived C/t. The actual
normalizing operator on the SAME representation carrier restricts to the
corresponding range equivalence and character relation. Character exchange
and diagonal noninvariance are not source premises. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalDiagonalR46
open Representation B3LinearOriginalProjectorR46 B3LinearSignProjectorsR46
open B3LinearCrossedOperatorsR46

section Algebra
variable {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
  (delta : A ≃ₐ[K] A) (a b j : Aˣ)
  (ha : delta (a : A) = (a : A)) (hb : delta (b : A) = (b : A))
  (hj : delta (j : A) = -(j : A))

include ha hb in
theorem word_fixed (k : Fin 6) :
    delta (word (a : A) (b : A) k) = word (a : A) (b : A) k := by
  fin_cases k <;> simp [word,map_mul,ha,hb]

include ha hb hj in
theorem corrected_negated :
    delta ((corrected a b j : Aˣ) : A) = -((corrected a b j : Aˣ) : A) := by
  have haU : Units.map delta.toMonoidHom a = a := Units.ext ha
  have hbU : Units.map delta.toMonoidHom b = b := Units.ext hb
  have hInv : delta (((longest a b)⁻¹ : Aˣ) : A) = (((longest a b)⁻¹ : Aˣ) : A) := by
    have hh : Units.map delta.toMonoidHom (longest a b)⁻¹ = (longest a b)⁻¹ := by
      simp only [map_inv,longest,map_mul,haU,hbU]
    exact congrArg (fun u : Aˣ => (u : A)) hh
  change delta ((((longest a b)⁻¹ : Aˣ) : A) * (j : A)) =
    -((((longest a b)⁻¹ : Aˣ) : A) * (j : A))
  rw [map_mul,hInv,hj,mul_neg]

include ha hb hj in
theorem normalized_negated (t : K) (ht : t ≠ 0) :
    delta (normalized (corrected a b j) t ht) =
      -normalized (corrected a b j) t ht := by
  change delta (t⁻¹ • ((corrected a b j : Aˣ) : A)) =
    -(t⁻¹ • ((corrected a b j : Aˣ) : A))
  rw [map_smul,corrected_negated delta a b j ha hb hj,smul_neg]

variable {n : Type*} [Fintype n] [DecidableEq n]
  (eta : Matrix n n K →ₐ[K] A)
  (hwords : ∀ M : Matrix n n K, ∃ coeff : Fin 6 → K,
    eta M = ∑ k, coeff k • word (a : A) (b : A) k)

include ha hb hwords in
theorem matrix_fixed (M : Matrix n n K) : delta (eta M) = eta M := by
  obtain ⟨coeff,hM⟩ := hwords M
  rw [hM,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,word_fixed delta a b ha hb]

include ha hb hj hwords in
theorem original_projector_exchange (i : n) (t : K) (ht : t ≠ 0) :
    delta (originalProjector eta i (normalized (corrected a b j) t ht)) =
      originalProjector eta i (-normalized (corrected a b j) t ht) := by
  simp only [originalProjector,projector,map_smul,map_add,map_mul,
    matrix_fixed delta a b ha hb eta hwords,
    normalized_negated delta a b j ha hb hj]

end Algebra

section RangeTransport
variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (rho : Representation K G V) (e d : IntertwiningMap rho rho)
  (D : (Module.End K V)ˣ)
  (hproj : D.val * e.toLinearMap * D.inv = d.toLinearMap)

include hproj in
theorem range_operator_identity : D.val * e.toLinearMap = d.toLinearMap * D.val := by
  have h := congrArg (fun T : Module.End K V => T * D.val) hproj
  simpa only [mul_assoc,D.inv_val,mul_one] using h

def diagonalRangeMap : LinearMap.range e.toLinearMap →ₗ[K] LinearMap.range d.toLinearMap :=
  (D.val.comp (LinearMap.range e.toLinearMap).subtype).codRestrict _ (by
    intro x
    obtain ⟨v,hv⟩ := x.property
    refine ⟨D.val v,?_⟩
    change d.toLinearMap (D.val v) = D.val (x : V)
    rw [←hv]
    exact (LinearMap.congr_fun (range_operator_identity rho e d D hproj) v).symm)

theorem diagonalRangeMap_bijective : Function.Bijective (diagonalRangeMap rho e d D hproj) := by
  constructor
  · intro x y h
    apply Subtype.ext
    have hh := congrArg (fun z : LinearMap.range d.toLinearMap => D.inv (z : V)) h
    change D.inv (D.val (x : V)) = D.inv (D.val (y : V)) at hh
    simpa only [←Module.End.mul_apply,D.inv_val,Module.End.one_apply] using hh
  · intro y
    obtain ⟨v,hv⟩ := y.property
    refine ⟨⟨e (D.inv v), D.inv v, rfl⟩,?_⟩
    apply Subtype.ext
    change D.val (e (D.inv v)) = (y : V)
    exact (LinearMap.congr_fun hproj v).trans hv

def diagonalRangeEquiv : LinearMap.range e.toLinearMap ≃ₗ[K] LinearMap.range d.toLinearMap :=
  LinearEquiv.ofBijective (diagonalRangeMap rho e d D hproj)
    (diagonalRangeMap_bijective rho e d D hproj)

variable (deltaG : MulAut G)
  (hcov : ∀ g, D.val * rho g * D.inv = rho (deltaG g))

def original_range_diagonal_equiv :
    Representation.Equiv e.range.toRepresentation
      (d.range.toRepresentation.comp deltaG.toMonoidHom) where
  __ := diagonalRangeEquiv rho e d D hproj
  isIntertwining' g := by
    ext x
    have hh := congrArg (fun T : Module.End K V => T * D.val) (hcov g)
    have hv : D.val * rho g = rho (deltaG g) * D.val := by
      simpa only [mul_assoc,D.inv_val,mul_one] using hh
    exact LinearMap.congr_fun hv (x : V)

end RangeTransport

section OriginalSignAction
variable {K A G V n : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
  [Group G] [AddCommGroup V] [Module K V] [Fintype n] [DecidableEq n]
  (rho : Representation K G V) (alpha : A ≃ₐ[K] IntertwiningMap rho rho)
  (delta : A ≃ₐ[K] A) (deltaG : MulAut G) (D : (Module.End K V)ˣ)
  (hcov : ∀ g, D.val * rho g * D.inv = rho (deltaG g))
  (hconj : ∀ x : A, D.val * (alpha x).toLinearMap * D.inv = (alpha (delta x)).toLinearMap)
  (a b j : Aˣ) (ha : delta (a : A) = (a : A)) (hb : delta (b : A) = (b : A))
  (hj : delta (j : A) = -(j : A))
  (eta : Matrix n n K →ₐ[K] A)
  (hwords : ∀ M : Matrix n n K, ∃ coeff : Fin 6 → K,
    eta M = ∑ k, coeff k • word (a : A) (b : A) k)

def original_sign_diagonal_equiv (i : n) (t : K) (ht : t ≠ 0) :
    Representation.Equiv
      (alpha (originalProjector eta i (normalized (corrected a b j) t ht))).range.toRepresentation
      ((alpha (originalProjector eta i (-normalized (corrected a b j) t ht))).range.toRepresentation.comp
        deltaG.toMonoidHom) :=
  original_range_diagonal_equiv rho _ _ D (by
    rw [hconj,original_projector_exchange delta a b j ha hb hj eta hwords]) deltaG hcov

end OriginalSignAction
end Feit.B3LinearOriginalDiagonalR46
