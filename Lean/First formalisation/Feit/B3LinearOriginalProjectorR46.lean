import Feit.B3LinearSignProjectorsR46

/-! Linear B3 Step1 on the SAME original crossed A2-isotypic block.
The raw HL matrix-factor dictionary is the six A2 words and the independent
two-coset decomposition H+HC. The source does not supply centrality of C,
a normalized involution, primitive sign idempotents, or irreducible ranges.
Individual Murphy eigenvalues and the original J square give those first
three conclusions. Coefficient-field/source existence remains explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalProjectorR46
open B3LinearCrossedOperatorsR46 B3LinearSignProjectorsR46
open E6FullTwistNormalizationR43 PrimitiveIdempotentR2

variable {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]

def word (a b : A) (k : Fin 6) : A := ![1,a,b,a*b,b*a,a*b*a] k

theorem corrected_commutes_word (a b j : Aˣ)
    (hbraid : a*b*a=b*a*b) (hja : j*a=b*j) (hjb : j*b=a*j) (k : Fin 6) :
    Commute ((corrected a b j : Aˣ) : A) (word (a : A) (b : A) k) := by
  have ha : Commute ((corrected a b j : Aˣ) : A) (a : A) :=
    congrArg (fun u : Aˣ => (u : A)) (corrected_commutes_left a b j hbraid hja).eq
  have hb : Commute ((corrected a b j : Aˣ) : A) (b : A) :=
    congrArg (fun u : Aˣ => (u : A)) (corrected_commutes_right a b j hbraid hjb).eq
  fin_cases k
  · exact Commute.one_right _
  · exact ha
  · exact hb
  · exact ha.mul_right hb
  · exact hb.mul_right ha
  · exact (ha.mul_right hb).mul_right ha

section Factor
variable {n : Type*} [Fintype n] [DecidableEq n]
  (eta : Matrix n n K →ₐ[K] A) (a b j : Aˣ)
  (hbraid : a*b*a=b*a*b) (hja : j*a=b*j) (hjb : j*b=a*j)
  (hwords : ∀ M : Matrix n n K, ∃ coeff : Fin 6 → K,
    eta M = ∑ k, coeff k • word (a : A) (b : A) k)

include hbraid hja hjb hwords in
theorem corrected_commutes_matrix (M : Matrix n n K) :
    Commute (eta M) ((corrected a b j : Aˣ) : A) := by
  obtain ⟨coeff,hcoeff⟩ := hwords M
  rw [hcoeff]
  exact (Commute.sum_right Finset.univ _ _ (fun k _ =>
    (corrected_commutes_word a b j hbraid hja hjb k).smul_right (coeff k))).symm

end Factor

section Normalization
variable {n : Type*} [Fintype n] [DecidableEq n]
  (eta : Matrix n n K →ₐ[K] A) (C : Aˣ) (t : K) (ht : t ≠ 0)

def normalized : A := (normalizedUnit C t ht).val

theorem normalized_square_from (hC : C.val ^ 2 = t ^ 2 • (1 : A)) :
    normalized C t ht * normalized C t ht = 1 := by
  have h := congrArg (fun u : Aˣ => (u : A)) (normalized_square C t ht hC)
  simpa only [Units.val_pow_eq_pow_val,Units.val_one,pow_two,Units.val_mul,normalized] using h

theorem normalized_commutes (hcomm : ∀ M, Commute (eta M) C.val) (M : Matrix n n K) :
    Commute (eta M) (normalized C t ht) := (hcomm M).smul_right t⁻¹

theorem normalized_span
    (hspan : ∀ x : A, ∃ M N : Matrix n n K, x = eta M + eta N * C.val) (x : A) :
    ∃ M N : Matrix n n K, x = eta M + eta N * normalized C t ht := by
  obtain ⟨M,N,hx⟩ := hspan x
  refine ⟨M,t • N,?_⟩
  change x = eta M + eta (t • N) * (t⁻¹ • C.val)
  rw [map_smul,smul_mul_smul_comm,mul_inv_cancel₀ ht,one_smul]
  exact hx

theorem normalized_independent
    (hind : ∀ M N : Matrix n n K, eta M + eta N * C.val = 0 → M=0 ∧ N=0)
    (M N : Matrix n n K) (h : eta M + eta N * normalized C t ht = 0) :
    M=0 ∧ N=0 := by
  have hraw : eta M + eta (t⁻¹ • N) * C.val = 0 := by
    change eta M + eta N * (t⁻¹ • C.val) = 0 at h
    simpa only [map_smul,smul_mul_assoc,mul_smul_comm] using h
  obtain ⟨hM,hN⟩ := hind M (t⁻¹ • N) hraw
  exact ⟨hM,(smul_eq_zero.mp hN).resolve_left (inv_ne_zero ht)⟩

theorem normalized_projector_primitive (i : n)
    (hC : C.val ^ 2 = t ^ 2 • (1 : A))
    (hcomm : ∀ M, Commute (eta M) C.val)
    (hspan : ∀ x : A, ∃ M N : Matrix n n K, x = eta M + eta N * C.val)
    (hind : ∀ M N : Matrix n n K, eta M + eta N * C.val = 0 → M=0 ∧ N=0) :
    IsPrimitive (originalProjector eta i (normalized C t ht)) :=
  originalProjector_primitive eta i _ (normalized_square_from C t ht hC)
    (normalized_commutes eta C t ht hcomm) (normalized_span eta C t ht hspan)
    (normalized_independent eta C t ht hind)

end Normalization

theorem original_projector_primitive {n V Tab : Type*} [Fintype n] [DecidableEq n]
    [AddCommGroup V] [Module K V]
    (eta : Matrix n n K →ₐ[K] A) (i : n) (shape : Fin 3) (q : K) (hq : q ≠ 0)
    (a b j : Aˣ) (hbraid : a*b*a=b*a*b) (hja : j*a=b*j) (hjb : j*b=a*j)
    (hwords : ∀ M : Matrix n n K, ∃ coeff : Fin 6 → K,
      eta M = ∑ k, coeff k • word (a : A) (b : A) k)
    (sigma : A →ₐ[K] Module.End K V) (hsigma : Function.Injective sigma)
    (basis : Module.Basis Tab K V) (labels : Tab → Equiv.Perm (Fin 3))
    (hMurphy : ∀ s k, sigma (B3LinearA2FullTwistR46.murphy (a : A) (b : A) k) (basis s) =
      q ^ ((k.val : ℤ) + B3LinearA2FullTwistR46.content shape (labels s k)) • basis s)
    (hJ : (j : A) ^ 2 = q ^ 6 • (1 : A))
    (t : K) (ht : t ≠ 0) (htq : t ^ 2 = q ^ residualExponent shape)
    (hspan : ∀ x : A, ∃ M N : Matrix n n K,
      x = eta M + eta N * ((corrected a b j : Aˣ) : A))
    (hind : ∀ M N : Matrix n n K,
      eta M + eta N * ((corrected a b j : Aˣ) : A) = 0 → M=0 ∧ N=0) :
    IsPrimitive (originalProjector eta i (normalized (corrected a b j) t ht)) := by
  have hC : ((corrected a b j : Aˣ) : A) ^ 2 = t ^ 2 • (1 : A) := by
    rw [htq]
    exact original_corrected_square shape q hq a b j hbraid hja hjb
      sigma hsigma basis labels hMurphy hJ
  exact normalized_projector_primitive eta (corrected a b j) t ht i hC
    (corrected_commutes_matrix eta a b j hbraid hja hjb hwords) hspan hind

end Feit.B3LinearOriginalProjectorR46
