import Feit.E6JucysMurphyScalarR43
import Feit.HeckeJucysMurphyNormalizationR43
import Feit.TypeA5FullTwistProductR43

/-! The original A5 full-twist scalar derivation, on the actual presented Hecke
algebra and the SAME seminormal module. The six concrete word identities and
Murphy normalization are proved. Only precise individual Hu--Mathas eigenvalues
on the supplied original basis/tableau labelling remain input. -/
noncomputable section
namespace Feit.E6ConcreteFullTwistR43
open HeckeJucysMurphyNormalizationR43 E6JucysMurphyScalarR43
open PartitionJordanStringsR3 E6PartitionNormalizationR43

variable {K : Type*} [Field K]

/-- Extension beyond the five actual generators is unused by the bounded proof. -/
def generatorSequence (q : K) (k : ℕ) : CoxeterHeckePresentationR2.TypeA K 6 q :=
  if hk : k < 5 then TypeA5FullTwistProductR43.simple q ⟨k, hk⟩ else 0

theorem generatorSequence_sq (q : K) (k : ℕ) (hk : k < 5) :
    generatorSequence q k * generatorSequence q k =
      (q - 1) • generatorSequence q k + q • (1 : CoxeterHeckePresentationR2.TypeA K 6 q) := by
  simpa [generatorSequence, hk, TypeA5FullTwistProductR43.simple,
    Algebra.smul_def, map_sub] using
    CoxeterHeckePresentationR2.generator_sq K (CoxeterMatrix.A 5) (fun _ => q) ⟨k, hk⟩

theorem murphyWord_eq_jucys (q : K) (k : Fin 6) :
    murphyWord (generatorSequence q) k.val = TypeA5FullTwistProductR43.jucys q k := by
  fin_cases k <;>
    simp [murphyWord, generatorSequence, TypeA5FullTwistProductR43.jucys,
      CoxeterHeckePresentationR2.word_cons, CoxeterHeckePresentationR2.word_nil, mul_assoc]

def additive (q : K) (k : Fin 6) : CoxeterHeckePresentationR2.TypeA K 6 q :=
  additiveMurphy q (generatorSequence q) k.val

theorem jucys_normalized (q : K) (hq : q ≠ 0) (k : Fin 6) :
    TypeA5FullTwistProductR43.jucys q k = q ^ k.val • (1 + (q - 1) • additive q k) := by
  rw [← murphyWord_eq_jucys]
  exact recursive_normalized_bounded q hq (generatorSequence q) 5
    (generatorSequence_sq q) k.val (by omega)

variable {V Tab : Type*} [AddCommGroup V] [Module K V]
  (mu : PartitionOf 6) (q : K) (hq : q ≠ 0)
  (beta : CoxeterHeckePresentationR2.TypeA K 6 q →ₐ[K] Module.End K V)
  (b : Module.Basis Tab K V) (labels : Tab → (Fin 6 ≃ Cells mu))
  (hseminormal : ∀ t k, (1 + (q - 1) • beta (additive q k)) (b t) =
    q ^ cellContent mu (labels t k) • b t)

include hq in
theorem normalized_image (k : Fin 6) :
    beta (TypeA5FullTwistProductR43.jucys q k) =
      q ^ k.val • (1 + (q - 1) • beta (additive q k)) := by
  simpa only [map_smul, map_add, map_one] using congrArg beta (jucys_normalized q hq k)

include hq hseminormal in
/-- The full scalar formula is an original derived conclusion. Neither a
full-twist scalar nor a word-product identity is an input to this theorem. -/
theorem full_twist_scalar :
    beta (TypeA5FullTwistProductR43.delta q) ^ 2 =
      q ^ naturalExponent mu • (1 : Module.End K V) :=
  E6JucysMurphyScalarR43.full_twist_scalar mu q hq b labels
    (fun k => beta (TypeA5FullTwistProductR43.jucys q k))
    (fun k => beta (additive q k)) (normalized_image q hq beta) hseminormal
    (beta (TypeA5FullTwistProductR43.delta q))
    (TypeA5FullTwistProductR43.full_twist_image q beta.toMonoidHom)

include hq in
/-- Faithfulness transfers the derived scalar from this same seminormal module
back to its concrete simple Hecke component. -/
theorem full_twist_component {A : Type*} [Ring A] [Algebra K A]
    (H : CoxeterHeckePresentationR2.TypeA K 6 q →ₐ[K] A)
    (sigma : A →ₐ[K] Module.End K V) (hsigma : Function.Injective sigma)
    (hseminormalComponent : ∀ t k, (1 + (q - 1) • sigma (H (additive q k))) (b t) =
      q ^ cellContent mu (labels t k) • b t) :
    H (TypeA5FullTwistProductR43.delta q) ^ 2 = q ^ naturalExponent mu • (1 : A) := by
  apply hsigma
  simpa only [map_pow, map_smul, map_one, AlgHom.comp_apply] using
    full_twist_scalar mu q hq (sigma.comp H) b labels hseminormalComponent

end Feit.E6ConcreteFullTwistR43
