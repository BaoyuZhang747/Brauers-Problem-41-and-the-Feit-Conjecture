import Feit.TypeA3FullTwistProductR52
import Feit.HeckeJucysMurphyNormalizationR43
import Feit.E6JucysMurphyScalarR43

/-! The manuscript's actual four-letter full-twist scalar on the SAME
seminormal module. The braid product and additive-Murphy normalization are
proved on the presented TypeA K 4 q algebra. Only the individual additive
Murphy eigenvalues are source inputs, not the full-twist scalar or a
normalized-involution conclusion. The five-partition exponent census is
separate E7 work; this file proves the formula for the original PartitionOf4. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.TypeA3FullTwistScalarR52
open PartitionJordanStringsR3
open HeckeJucysMurphyNormalizationR43

variable (mu : PartitionOf 4)

abbrev Cells := Σ i : Fin 4, Fin (mu.val.rowLen i.val)

def cellContent (a : Cells mu) : ℤ := (a.2.val : ℤ) - (a.1.val : ℤ)

def partitionExponent : ℤ :=
  6 + ∑ i : Fin 4, ∑ j ∈ Finset.range (mu.val.rowLen i.val),
    ((j : ℤ) - (i.val : ℤ))

theorem tableau_exponent_sum (labels : Fin 4 ≃ Cells mu) :
    (∑ k : Fin 4, ((k.val : ℤ) + cellContent mu (labels k))) =
      partitionExponent mu := by
  rw [Finset.sum_add_distrib]
  have hbase : (∑ k : Fin 4, (k.val : ℤ)) = 6 := by decide
  rw [hbase, Equiv.sum_comp labels (cellContent mu)]
  simp only [partitionExponent, Cells, cellContent, Fintype.sum_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ => (j : ℤ) - (i.val : ℤ)) _

variable {K : Type*} [Field K]

/-- Only the three displayed generators are used in the bounded recurrence. -/
def generatorSequence (q : K) (k : ℕ) : CoxeterHeckePresentationR2.TypeA K 4 q :=
  if hk : k < 3 then TypeA3FullTwistProductR52.simple q ⟨k, hk⟩ else 0

theorem generatorSequence_sq (q : K) (k : ℕ) (hk : k < 3) :
    generatorSequence q k * generatorSequence q k =
      (q - 1) • generatorSequence q k +
        q • (1 : CoxeterHeckePresentationR2.TypeA K 4 q) := by
  simpa [generatorSequence, hk, TypeA3FullTwistProductR52.simple,
    Algebra.smul_def, map_sub] using
    CoxeterHeckePresentationR2.generator_sq K (CoxeterMatrix.A 3) (fun _ => q) ⟨k, hk⟩

theorem murphyWord_eq_jucys (q : K) (k : Fin 4) :
    murphyWord (generatorSequence q) k.val = TypeA3FullTwistProductR52.jucys q k := by
  fin_cases k <;>
    simp [murphyWord, generatorSequence, TypeA3FullTwistProductR52.jucys,
      CoxeterHeckePresentationR2.word_cons, CoxeterHeckePresentationR2.word_nil, mul_assoc]

def additive (q : K) (k : Fin 4) : CoxeterHeckePresentationR2.TypeA K 4 q :=
  additiveMurphy q (generatorSequence q) k.val

theorem jucys_normalized (q : K) (hq : q ≠ 0) (k : Fin 4) :
    TypeA3FullTwistProductR52.jucys q k =
      q ^ k.val • (1 + (q - 1) • additive q k) := by
  rw [← murphyWord_eq_jucys]
  exact recursive_normalized_bounded q hq (generatorSequence q) 3
    (generatorSequence_sq q) k.val (by omega)

variable {V Tab : Type*} [AddCommGroup V] [Module K V]
  (q : K) (hq : q ≠ 0)
  (beta : CoxeterHeckePresentationR2.TypeA K 4 q →ₐ[K] Module.End K V)
  (b : Module.Basis Tab K V) (labels : Tab → (Fin 4 ≃ Cells mu))
  (hseminormal : ∀ t k, (1 + (q - 1) • beta (additive q k)) (b t) =
    q ^ cellContent mu (labels t k) • b t)

include hq in
theorem normalized_image (k : Fin 4) :
    beta (TypeA3FullTwistProductR52.jucys q k) =
      q ^ k.val • (1 + (q - 1) • beta (additive q k)) := by
  simpa only [map_smul, map_add, map_one] using
    congrArg beta (jucys_normalized q hq k)

include hq hseminormal in
theorem individual_eigenvalue (t : Tab) (k : Fin 4) :
    beta (TypeA3FullTwistProductR52.jucys q k) (b t) =
      q ^ ((k.val : ℤ) + cellContent mu (labels t k)) • b t := by
  rw [normalized_image q hq beta, LinearMap.smul_apply, hseminormal, smul_smul]
  rw [← zpow_natCast q k.val, ← zpow_add₀ hq]

include hq hseminormal in
theorem full_twist_scalar :
    beta (TypeA3FullTwistProductR52.delta q) ^ 2 =
      q ^ partitionExponent mu • (1 : Module.End K V) := by
  have hproduct : beta (TypeA3FullTwistProductR52.delta q) ^ 2 =
      (List.ofFn (fun k => beta (TypeA3FullTwistProductR52.jucys q k))).prod :=
    TypeA3FullTwistProductR52.full_twist_image q beta.toMonoidHom
  rw [hproduct]
  apply b.ext
  intro t
  have h := E6JucysMurphyScalarR43.list_product_eigenvalue q hq
    (fun k => beta (TypeA3FullTwistProductR52.jucys q k))
    (fun k => (k.val : ℤ) + cellContent mu (labels t k)) (b t)
    (individual_eigenvalue mu q hq beta b labels hseminormal t)
    (List.ofFn (fun k : Fin 4 => k))
  simpa only [List.map_ofFn, Function.comp_def, List.sum_ofFn,
    tableau_exponent_sum, LinearMap.smul_apply, Module.End.one_apply] using h

include hq in
theorem full_twist_component {A : Type*} [Ring A] [Algebra K A]
    (H : CoxeterHeckePresentationR2.TypeA K 4 q →ₐ[K] A)
    (sigma : A →ₐ[K] Module.End K V) (hsigma : Function.Injective sigma)
    (hseminormalComponent : ∀ t k,
      (1 + (q - 1) • sigma (H (additive q k))) (b t) =
        q ^ cellContent mu (labels t k) • b t) :
    H (TypeA3FullTwistProductR52.delta q) ^ 2 =
      q ^ partitionExponent mu • (1 : A) := by
  apply hsigma
  simpa only [map_pow, map_smul, map_one, AlgHom.comp_apply] using
    full_twist_scalar mu q hq (sigma.comp H) b labels hseminormalComponent

end Feit.TypeA3FullTwistScalarR52
