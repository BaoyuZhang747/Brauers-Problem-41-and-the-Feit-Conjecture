import Feit.E6PartitionNormalizationR43

/-! The original scalar-product deduction in type_a_graph_model.tex, specialized
to the actual partitions of six used by split E6. Precise individual seminormal
eigenvalues are inputs. Their product and its exponent are derived on the SAME
basis/module. The longest-word/product braid identity and the normalization
of individual Murphy elements are separately visible inputs here. -/
noncomputable section
open scoped BigOperators
namespace Feit.E6JucysMurphyScalarR43
open PartitionJordanStringsR3 PartitionShapeEquivalenceR3
open E6InvolutionPartitionExponentsR43 E6PartitionNormalizationR43

section Eigenvalues
variable {K V J : Type*} [Field K] [AddCommGroup V] [Module K V]
  (q : K) (hq : q ≠ 0) (Y : J → Module.End K V) (exponent : J → ℤ)
  (x : V) (hY : ∀ j, Y j x = q ^ exponent j • x)

include hq hY in
theorem list_product_eigenvalue (l : List J) :
    (l.map Y).prod x = q ^ (l.map exponent).sum • x := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Module.End.mul_apply]
    rw [ih, map_smul, hY, smul_smul, mul_comm, ← zpow_add₀ hq]

end Eigenvalues

section Partition
variable (mu : PartitionOf 6)

/-- Literal padded coordinates of the six cells of the original Young diagram. -/
abbrev Cells := Σ i : Fin 6, Fin (mu.val.rowLen i.val)

def cellContent (a : Cells mu) : ℤ := (a.2.val : ℤ) - (a.1.val : ℤ)

/-- Only the bijection underlying a standard tableau is needed for this sum. -/
theorem tableau_exponent_sum (labels : Fin 6 ≃ Cells mu) :
    (∑ k : Fin 6, ((k.val : ℤ) + cellContent mu (labels k))) = partitionExponent mu := by
  rw [Finset.sum_add_distrib]
  have hbase : (∑ k : Fin 6, (k.val : ℤ)) = 15 := by decide
  rw [hbase, Equiv.sum_comp labels (cellContent mu)]
  simp only [partitionExponent, Cells, cellContent, Fintype.sum_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ => (j : ℤ) - (i.val : ℤ)) _

variable {K V Tab : Type*} [Field K] [AddCommGroup V] [Module K V]
  (q : K) (hq : q ≠ 0) (b : Module.Basis Tab K V)
  (labels : Tab → (Fin 6 ≃ Cells mu))
  (Y M : Fin 6 → Module.End K V)
  (hnormalized : ∀ k, Y k = q ^ k.val • (1 + (q - 1) • M k))
  (hseminormal : ∀ t k, (1 + (q - 1) • M k) (b t) =
    q ^ cellContent mu (labels t k) • b t)

include hq hnormalized hseminormal in
theorem individual_eigenvalue (t : Tab) (k : Fin 6) :
    Y k (b t) = q ^ ((k.val : ℤ) + cellContent mu (labels t k)) • b t := by
  rw [hnormalized, LinearMap.smul_apply, hseminormal, smul_smul]
  rw [← zpow_natCast q k.val, ← zpow_add₀ hq]

include hq hnormalized hseminormal in
/-- The scalar product is proved, not assumed as the cited seminormal input. -/
theorem product_scalar :
    (List.ofFn Y).prod = q ^ partitionExponent mu • (1 : Module.End K V) := by
  apply b.ext
  intro t
  have h := list_product_eigenvalue q hq Y
    (fun k => (k.val : ℤ) + cellContent mu (labels t k)) (b t)
    (individual_eigenvalue mu q hq b labels Y M hnormalized hseminormal t)
    (List.ofFn (fun k : Fin 6 => k))
  simpa only [List.map_ofFn, Function.comp_def, List.sum_ofFn,
    tableau_exponent_sum, LinearMap.smul_apply, Module.End.one_apply] using h

include hq hnormalized hseminormal in
/-- Once the independently checked braid identity is supplied, this is the
manuscript's full-twist scalar on the actual seminormal module. -/
theorem full_twist_scalar (Delta : Module.End K V)
    (hbraid : Delta ^ 2 = (List.ofFn Y).prod) :
    Delta ^ 2 = q ^ naturalExponent mu • (1 : Module.End K V) := by
  rw [hbraid, product_scalar mu q hq b labels Y M hnormalized hseminormal]
  rw [← naturalExponent_cast mu, zpow_natCast]

end Partition
end Feit.E6JucysMurphyScalarR43
