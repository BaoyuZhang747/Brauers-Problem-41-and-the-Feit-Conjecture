import Feit.E7MixedUpperProjectiveR49
import Feit.MatrixCocycleCoverR2

/-! The original upper matrices use a concrete finite C2 coefficient group.
The same original quotient model identifies its diagonal and field coordinates.
No cocycle or upper multiplication law is supplied: both are native outputs.
The retained central-cover constructor linearizes precisely these matrices. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7MixedUpperLinearizationR49
open E7MixedQuotientCocycleR48 E7MixedUpperProjectiveR49
open CentralCocycleExtension MatrixCocycleCoverR2 ProjectiveMatrixDuality

abbrev signGenerator : C2 := Multiplicative.ofAdd (1 : ZMod 2)

theorem signGenerator_square : signGenerator ^ 2 = 1 := by decide

theorem signHom_generator (d : C2) : signHom signGenerator signGenerator_square d = d :=
  generator_pow 2 d

variable {A : Type*} [Group A] (N : Subgroup A) [N.Normal]
  (f : ℕ) (hf : 2 ∣ f) (model : (A ⧸ N) ≃* C2 × Cf f)

def finiteCocycle : NormalizedCentralCocycle (A ⧸ N) C2 :=
  originalCocycle f hf model signGenerator signGenerator_square

/-- SAME finite coefficient cocycle evaluated on original quotient coordinates. -/
theorem finiteCocycle_value (a b : A) (k : ℕ)
    (hk : (model (QuotientGroup.mk' N a)).2 = Multiplicative.ofAdd (k : ZMod f)) :
    finiteCocycle N f hf model (QuotientGroup.mk' N a) (QuotientGroup.mk' N b) =
      (model (QuotientGroup.mk' N b)).1 ^ k := by
  rw [finiteCocycle, original_factor_value f hf model signGenerator signGenerator_square _ _ k hk,
    signHom_generator]

section Upper
variable {D K : Type*} [Group D] [Field K]
  (f : ℕ) [NeZero f] (hf : 2 ∣ f) (act : Cf f →* MulAut D)
  {r : ℕ} (R : D →* (Matrix (Fin r) (Fin r) K)ˣ)
  (T : (Matrix (Fin r) (Fin r) K)ˣ) (hTf : T^f=1)
  (lambda : D →* Kˣ)
  (hcov : ∀ d, T * R d = scalar (lambda d) * R (act (fieldGenerator f) d) * T)
  (hlambda : ∀ d, lambda (act (fieldGenerator f) d)=lambda d)
  (N : Subgroup (D ⋊[act] Cf f)) [N.Normal]
  (model : ((D ⋊[act] Cf f) ⧸ N) ≃* C2 × Cf f)
  (s : Kˣ) (hs : s^2=1)
  (hfield : ∀ a : D ⋊[act] Cf f, (model (QuotientGroup.mk' N a)).2=a.right)
  (hdiag : ∀ a : D ⋊[act] Cf f, lambda a.left=
    signHom s hs ((model (QuotientGroup.mk' N a)).1))

include hfield hdiag in
theorem same_original_upper_factor (a b : D ⋊[act] Cf f) :
    signHom s hs (finiteCocycle N f hf model (QuotientGroup.mk' N a) (QuotientGroup.mk' N b)) =
      lambda b.left ^ a.right.toAdd.val := by
  have hk : (model (QuotientGroup.mk' N a)).2 =
      Multiplicative.ofAdd (a.right.toAdd.val : ZMod f) := by
    rw [hfield]
    exact (congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val a.right.toAdd)).symm
  rw [finiteCocycle_value N f hf model a b a.right.toAdd.val hk, map_pow, ← hdiag b]

include hTf hcov hlambda hfield hdiag in
theorem original_upper_factor_law (a b : D ⋊[act] Cf f) :
    upperMatrix f act R T a * upperMatrix f act R T b =
      scalar (signHom s hs (finiteCocycle N f hf model
        (QuotientGroup.mk' N a) (QuotientGroup.mk' N b))) * upperMatrix f act R T (a*b) := by
  rw [same_original_upper_factor f hf act lambda N model s hs hfield hdiag]
  exact upperMatrix_mul f act R T hTf lambda hcov hlambda a b

/-- Actual ordinary matrix representation of the concrete finite central cover. -/
def originalUpper : Representation K (Extension N (finiteCocycle N f hf model)) (Fin r → K) :=
  upperRepresentation N (finiteCocycle N f hf model) (signHom s hs)
    (upperMatrix f act R T) (upperMatrix_one f act R T)
    (original_upper_factor_law f hf act R T hTf lambda hcov hlambda N model s hs hfield hdiag)

theorem originalUpper_normal (n : N) :
    LinearMap.toMatrix'
      (originalUpper f hf act R T hTf lambda hcov hlambda N model s hs hfield hdiag
        (normalInclusion N (finiteCocycle N f hf model) n)) = upperMatrix f act R T n := by
  rw [originalUpper, upperRepresentation_matrix, upperUnits_normal]

theorem originalUpper_central (z : C2) :
    LinearMap.toMatrix'
      (originalUpper f hf act R T hTf lambda hcov hlambda N model s hs hfield hdiag
        (centralInclusion N (finiteCocycle N f hf model) z)) =
      ((signHom s hs z : Kˣ) : K) • (1 : Matrix (Fin r) (Fin r) K) := by
  rw [originalUpper, upperRepresentation_matrix, upperUnits_central, scalar_coe]

end Upper

#check signGenerator_square
#check signHom_generator
#check finiteCocycle
#check finiteCocycle_value
#check same_original_upper_factor
#check original_upper_factor_law
#check originalUpper
#check originalUpper_normal
#check originalUpper_central

end Feit.E7MixedUpperLinearizationR49
