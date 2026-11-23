import Feit.FiniteFieldFixedMatricesR3

/-! A Frobenius-fixed Gram isometry has coefficients in the embedded
quadratic finite field. The q-squared equation is derived from its actual
Gram equation and the Hermitian form; it is not an ambient involution.
The resulting equivalence is the literal coefficient embedding. -/

noncomputable section
namespace Feit.FiniteUnitaryFixedMatricesR3
open MatrixGraphFrobeniusR3 FiniteFieldFixedMatricesR3

variable {I E L : Type*} [Fintype I] [DecidableEq I] [Field E] [Field L]

def unitaryGroup (σ : L ≃+* L) (H : (Matrix I I L)ˣ) :
    Subgroup (Matrix I I L)ˣ :=
  (twisted σ H).toMonoidHom.eqLocus (MonoidHom.id _)

theorem mem_unitaryGroup (σ : L ≃+* L) (H u : (Matrix I I L)ˣ) :
    u ∈ unitaryGroup σ H ↔ (u.val.map σ).transpose * H.val * u.val = H.val :=
  twisted_fixed_iff_gram σ H u

theorem coefficient_square_fixed (σ : L ≃+* L) (H u : (Matrix I I L)ˣ)
    (hH : (H.val.map σ).transpose = H.val)
    (hu : u ∈ unitaryGroup σ H) :
    coefficients (σ.trans σ) u = u := by
  have hgram := (mem_unitaryGroup σ H u).mp hu
  have htrans := congrArg (fun X : Matrix I I L => (X.map σ).transpose) hgram
  have hmapmul (A B : Matrix I I L) : (A * B).map σ = A.map σ * B.map σ :=
    σ.toRingHom.mapMatrix.map_mul A B
  have hmapped : ((u.val.map σ).transpose * H.val) *
      ((u.val.map σ).map σ) = H.val := by
    simpa only [hmapmul, Matrix.transpose_mul, Matrix.transpose_map,
      Matrix.transpose_transpose, hH, Matrix.mul_assoc] using htrans
  have hleft : IsUnit ((u.val.map σ).transpose * H.val) := by
    exact ((inverseTranspose (coefficients σ u))⁻¹ * H).isUnit
  have heq := hleft.mul_left_cancel (hmapped.trans hgram.symm)
  apply Units.ext
  change u.val.map (σ.trans σ) = u.val
  exact heq

omit [Fintype I] [DecidableEq I] in
theorem map_sigma_transpose (e : E →+* L) (τ : E ≃+* E) (σ : L ≃+* L)
    (hcomm : ∀ x, σ (e x) = e (τ x)) (X : Matrix I I E) :
    ((X.map τ).transpose).map e = ((X.map e).map σ).transpose := by
  ext i j
  exact (hcomm (X j i)).symm

theorem unitEmbedding_mem_iff (e : E →+* L) (τ : E ≃+* E) (σ : L ≃+* L)
    (hcomm : ∀ x, σ (e x) = e (τ x)) (H v : (Matrix I I E)ˣ) :
    unitEmbedding e v ∈ unitaryGroup σ (unitEmbedding e H) ↔
      v ∈ unitaryGroup τ H := by
  rw [mem_unitaryGroup, mem_unitaryGroup]
  have hm (A B : Matrix I I E) : (A * B).map e = A.map e * B.map e :=
    e.mapMatrix.map_mul A B
  have hmap : (((v.val.map τ).transpose * H.val * v.val).map e) =
      (((unitEmbedding e v).val.map σ).transpose * (unitEmbedding e H).val *
        (unitEmbedding e v).val) := by
    rw [hm, hm, map_sigma_transpose e τ σ hcomm]
    rfl
  rw [← hmap]
  change ((v.val.map τ).transpose * H.val * v.val).map e = H.val.map e ↔ _
  exact ⟨fun h => Matrix.ext fun i j =>
    e.injective (congrFun (congrFun h i) j), fun h => congrArg (fun X => X.map e) h⟩

section Finite
variable [Finite E]

theorem exists_unitary_preimage (e : E →+* L) (τ : E ≃+* E) (σ : L ≃+* L)
    (hcomm : ∀ x, σ (e x) = e (τ x))
    (hpower : ∀ x, σ (σ x) = x ^ Nat.card E)
    (H : (Matrix I I E)ˣ) (hH : (H.val.map τ).transpose = H.val)
    (u : unitaryGroup σ (unitEmbedding e H)) :
    ∃ v : unitaryGroup τ H, unitEmbedding e v.val = u.val := by
  have hHe : (((unitEmbedding e H).val).map σ).transpose = (unitEmbedding e H).val := by
    rw [unitEmbedding_val, ← map_sigma_transpose e τ σ hcomm, hH]
  have hsq := coefficient_square_fixed σ (unitEmbedding e H) u.val hHe u.property
  obtain ⟨v, hv⟩ := (fixed_iff_exists_unit e (σ.trans σ) hpower u.val).mp hsq
  have hvmem : v ∈ unitaryGroup τ H :=
    (unitEmbedding_mem_iff e τ σ hcomm H v).mp (hv ▸ u.property)
  exact ⟨⟨v, hvmem⟩, hv⟩

def finiteUnitaryFixedEquiv (e : E →+* L) (τ : E ≃+* E) (σ : L ≃+* L)
    (hcomm : ∀ x, σ (e x) = e (τ x))
    (hpower : ∀ x, σ (σ x) = x ^ Nat.card E)
    (H : (Matrix I I E)ˣ) (hH : (H.val.map τ).transpose = H.val) :
    unitaryGroup τ H ≃* unitaryGroup σ (unitEmbedding e H) :=
  MulEquiv.ofBijective
    (((unitEmbedding e).comp (unitaryGroup τ H).subtype).codRestrict _
      (fun v => (unitEmbedding_mem_iff e τ σ hcomm H v.val).mpr v.property))
    ⟨fun _ _ h => Subtype.ext (unitEmbedding_injective e (congrArg Subtype.val h)), by
      intro u
      obtain ⟨v, hv⟩ := exists_unitary_preimage e τ σ hcomm hpower H hH u
      exact ⟨v, Subtype.ext hv⟩⟩

@[simp] theorem finiteUnitaryFixedEquiv_val (e : E →+* L) (τ : E ≃+* E)
    (σ : L ≃+* L) (hcomm : ∀ x, σ (e x) = e (τ x))
    (hpower : ∀ x, σ (σ x) = x ^ Nat.card E)
    (H : (Matrix I I E)ˣ) (hH : (H.val.map τ).transpose = H.val)
    (u : unitaryGroup τ H) :
    (finiteUnitaryFixedEquiv e τ σ hcomm hpower H hH u).val.val = u.val.val.map e := rfl

end Finite

section Quadratic
variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
    (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)

theorem qFrobenius_commute (x : K) :
    qFrobeniusEquiv F L (e x) = e (QuadraticFiniteFieldTraceOneR2.sigma F K hquad x) := by
  rw [qFrobeniusEquiv_apply, QuadraticFiniteFieldTraceOneR2.sigma_apply, map_pow]

include hquad in
theorem qFrobenius_square (x : L) :
    qFrobeniusEquiv F L (qFrobeniusEquiv F L x) = x ^ Nat.card K := by
  rw [qFrobeniusEquiv_apply, qFrobeniusEquiv_apply, ← pow_mul,
    QuadraticFiniteFieldTraceOneR2.card_eq F K hquad, pow_two]

def quadraticUnitaryFixedEquiv (H : (Matrix I I K)ˣ)
    (hH : (H.val.map (QuadraticFiniteFieldTraceOneR2.sigma F K hquad)).transpose = H.val) :
    unitaryGroup (QuadraticFiniteFieldTraceOneR2.sigma F K hquad).toRingEquiv H ≃*
      unitaryGroup (qFrobeniusEquiv F L) (unitEmbedding e.toRingHom H) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  exact finiteUnitaryFixedEquiv e.toRingHom
    (QuadraticFiniteFieldTraceOneR2.sigma F K hquad).toRingEquiv
    (qFrobeniusEquiv F L) (qFrobenius_commute F K L hquad e)
    (qFrobenius_square F K L hquad) H hH

@[simp] theorem quadraticUnitaryFixedEquiv_val (H : (Matrix I I K)ˣ)
    (hH : (H.val.map (QuadraticFiniteFieldTraceOneR2.sigma F K hquad)).transpose = H.val)
    (u : unitaryGroup (QuadraticFiniteFieldTraceOneR2.sigma F K hquad).toRingEquiv H) :
    (quadraticUnitaryFixedEquiv F K L hquad e H hH u).val.val = u.val.val.map e := rfl

end Quadratic
end Feit.FiniteUnitaryFixedMatricesR3
