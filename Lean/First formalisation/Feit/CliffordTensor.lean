import Feit.CliffordHom

/-!
# The ordinary tensor module from any actual inverse-factor parameter

The projective parameter consists of actual invertible linear operators on
the genuine quotient. Opposite factors cancel in the literal tensor action
on M tensor E, producing an ordinary representation with the expected normal
restriction. No irreducibility or Clifford-parametrisation statement is an input.
-/

noncomputable section
open scoped TensorProduct

namespace Feit.CliffordHom

variable {K G E M : Type*} [Field K] [Group G]
variable [AddCommGroup E] [Module K E] [AddCommGroup M] [Module K M]
variable {N : Subgroup G} [N.Normal] {ρ : Representation K N E}

/-- A projective parameter with the literal inverse factor of the extension. -/
structure InverseParameter (P : Extension N ρ) (M : Type*)
    [AddCommGroup M] [Module K M] where
  operators : G ⧸ N → (Module.End K M)ˣ
  mul : ∀ q r : G ⧸ N,
    (operators q : Module.End K M) * (operators r : Module.End K M) =
      ((P.factor q r : K)⁻¹) • (operators (q * r) : Module.End K M)

namespace InverseParameter

variable {P : Extension N ρ} (B : InverseParameter P M)

/-- Normalization is forced by the factor law and actual invertibility. -/
@[simp] theorem operators_one : B.operators 1 = 1 := by
  have hm := B.mul 1 1
  rw [P.normalized.1, Units.val_one, inv_one, one_smul, one_mul] at hm
  have heq := congrArg
    (fun A : Module.End K M => A * ((B.operators 1)⁻¹ : (Module.End K M)ˣ)) hm
  apply Units.ext
  simpa only [mul_assoc, Units.mul_inv, mul_one, Units.val_one] using heq

/-- The actual ordinary tensor representation, parameter first. -/
def tensorRepresentation : Representation K G (M ⊗[K] E) where
  toFun g := TensorProduct.map
    (B.operators (QuotientGroup.mk' N g) : Module.End K M) (P.projective g).toLinearMap
  map_one' := by
    ext m e
    simp [P.projective_one]
  map_mul' g h := by
    ext m e
    change (B.operators (QuotientGroup.mk' N (g * h)) : Module.End K M) m ⊗ₜ[K]
        P.projective (g * h) e =
      ((B.operators (QuotientGroup.mk' N g) : Module.End K M)
        ((B.operators (QuotientGroup.mk' N h) : Module.End K M) m)) ⊗ₜ[K]
        P.projective g (P.projective h e)
    have hb := LinearMap.congr_fun (B.mul (QuotientGroup.mk' N g) (QuotientGroup.mk' N h)) m
    rw [← map_mul] at hb
    change (B.operators (QuotientGroup.mk' N g) : Module.End K M)
        ((B.operators (QuotientGroup.mk' N h) : Module.End K M) m) =
      ((P.factor (QuotientGroup.mk' N g) (QuotientGroup.mk' N h) : K)⁻¹) •
        (B.operators (QuotientGroup.mk' N (g * h)) : Module.End K M) m at hb
    rw [hb, P.mul]
    simp [TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]

@[simp] theorem tensorRepresentation_tmul (g : G) (m : M) (e : E) :
    B.tensorRepresentation g (m ⊗ₜ[K] e) =
      ((B.operators (QuotientGroup.mk' N g) : Module.End K M) m) ⊗ₜ[K]
        P.projective g e := rfl

/-- The normal restriction is literally copies of rho, not a character assumption. -/
theorem normal_restriction :
    B.tensorRepresentation.comp N.subtype =
      Representation.tprod (Representation.trivial K N M) ρ := by
  ext n m e
  have hn : QuotientGroup.mk' N (n : G) = 1 :=
    (QuotientGroup.eq_one_iff (n : G)).mpr n.property
  change ((B.operators (QuotientGroup.mk' N (n : G)) : Module.End K M) m) ⊗ₜ[K]
      P.projective (n : G) e = m ⊗ₜ[K] ρ n e
  rw [hn, B.operators_one, P.normal]
  rfl

end InverseParameter
end Feit.CliffordHom
