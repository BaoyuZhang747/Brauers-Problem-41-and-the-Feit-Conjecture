import Feit.OddDOriginalPrescribedPrimeThetaR58
import Feit.FiniteFieldFixedMatricesR3

/-! Original odd-D Spin radical and the prescribed theta_X.

The source clause is interpreted ONLY at the designated Clifford projection,
P_gamma and its radical, actual matching root parameters, rational odd-chain
Gram basis and Frobenius. The ordered SO products describe the SAME graded-
identity kernel; this requires the actual parabolic/root/cocharacter/basis
interpretation. Carter's root-product theorem alone does not identify an
arbitrary matrix predicate. All weights are even, so U(1)=U(2).

There is no source inhabitant here. No restricted U equivalence, fixed lift,
image, theta equality or value field is an input. Those point-group conclusions
are derived from the literal root products and the actual pi/F squares. No
global rational Spin-to-SO surjectivity or scheme isomorphism is asserted.
The nilpotent's differential matrix and the arbitrary prescribed psi_p remain
literal. Finite centre, properness and the full Case-B application are separate. -/

noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalSpinRadicalThetaR58
open CenteredJordanSumR2 OddDOriginalOrthogonalOddChainsR58
open WeightedReversalHermitianR2 WeightedMatrixFiltrationR2
open WeightedUnipotentSubgroupsR2 FiniteFieldFixedMatricesR3

variable {S F K Gbar : Type*} [Fintype S] [DecidableEq S]
  [Field F] [Finite F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
  [Group Gbar]

/-- The original rational Spin points, with their literal fixed-point inclusion. -/
def fixedSpin (sigma : Gbar →* Gbar) : Subgroup Gbar :=
  sigma.eqLocus (MonoidHom.id Gbar)

/-- The SAME radical's rational points inside the original rational Spin group. -/
def originalU (sigma : Gbar →* Gbar) (Ubar : Subgroup Gbar) :
    Subgroup (fixedSpin sigma) := Ubar.subgroupOf (fixedSpin sigma)

/-- The ordered product of the actual designated root parameters. -/
def rootWord {H : Type*} [Monoid H] {r : ℕ}
    (x : Fin r → K → H) (t : Fin r → K) : H :=
  (List.ofFn (fun i => x i (t i))).prod

private theorem extended_ne_zero (a : S → F) (ha : ∀ s, a s ≠ 0) :
    ∀ s, (algebraMap F K) (a s) ≠ 0 := by
  intro s h
  exact ha s ((algebraMap F K).injective (h.trans (map_zero _).symm))

private theorem gram_map (lengths : S → ℕ) (a : S → F) :
    (gram lengths a).map (algebraMap F K) =
      gram lengths (fun s => (algebraMap F K) (a s)) := by
  ext i j
  by_cases hij : CenteredStringHermitianR2.reversal lengths i = j
  · simp [gram, formMatrix, Matrix.diagonal_mul, coefficient,
      reversalMatrix, PEquiv.toMatrix_apply, Matrix.map_apply, hij]
  · simp [gram, formMatrix, Matrix.diagonal_mul, coefficient,
      reversalMatrix, PEquiv.toMatrix_apply, Matrix.map_apply, hij]

private theorem embedding_positive_iff (lengths : S → ℕ) (a : S → F)
    (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s))
    (v : (ChainMatrix (F := F) lengths)ˣ) :
    unitEmbedding (algebraMap F K) v ∈
        positiveOrthogonal lengths (fun s => (algebraMap F K) (a s))
          (extended_ne_zero a ha) hodd ↔
      v ∈ positiveOrthogonal lengths a ha hodd := by
  have hinj : Function.Injective
      ((algebraMap F K).mapMatrix : ChainMatrix (F := F) lengths →+*
        ChainMatrix (F := K) lengths) := by
    intro A B h
    ext i j
    exact (algebraMap F K).injective (congrFun (congrFun h i) j)
  have hform : unitEmbedding (algebraMap F K) v ∈
      orthogonal lengths (fun s => (algebraMap F K) (a s))
        (extended_ne_zero a ha) hodd ↔ v ∈ orthogonal lengths a ha hodd := by
    rw [orthogonal_iff_gram, orthogonal_iff_gram]
    have he : (algebraMap F K).mapMatrix
        (v.val.transpose * gram lengths a * v.val) =
        (unitEmbedding (algebraMap F K) v).val.transpose *
          gram lengths (fun s => (algebraMap F K) (a s)) *
          (unitEmbedding (algebraMap F K) v).val := by
      rw [map_mul, map_mul, unitEmbedding_val]
      change (v.val.map (algebraMap F K)).transpose *
        (gram lengths a).map (algebraMap F K) * v.val.map (algebraMap F K) = _
      rw [gram_map]
    rw [← he, ← gram_map]
    exact hinj.eq_iff
  have hfiltered : unitEmbedding (algebraMap F K) v ∈
      unitSubgroup K (weights lengths) 1 (by decide) ↔
        v ∈ unitSubgroup F (weights lengths) 1 (by decide) := by
    rw [mem_unitSubgroup, mem_unitSubgroup]
    have he : (unitEmbedding (algebraMap F K) v).val - 1 =
        (v.val - 1).map (algebraMap F K) := by
      change (algebraMap F K).mapMatrix v.val - 1 =
        (algebraMap F K).mapMatrix (v.val - 1)
      rw [map_sub, map_one]
    rw [he]
    constructor
    · intro h i j hij
      exact (algebraMap F K).injective ((h i j hij).trans (map_zero _).symm)
    · intro h i j hij
      change (algebraMap F K) ((v.val - 1) i j) = 0
      rw [h i j hij, map_zero]
  exact and_congr hform hfiltered

/-- Precise primitive clauses at the designated original Spin/SO parabolics.
The finite root order and both parameter families are actual corresponding root
maps. The SO-product predicate includes the fixed parabolic/Gram/cocharacter
interpretation, including its determinant-one and even-grading applicability.
The two Clifford maps and the coefficient map are the actual rational and
geometric maps; their square supplies no restricted-image conclusion. -/
structure OriginalRootInput (lengths : S → ℕ) (a : S → F)
    (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s))
    (sigma : Gbar →* Gbar) (Pbar Ubar : Subgroup Gbar)
    (piK : Gbar →* (ChainMatrix (F := K) lengths)ˣ)
    (piF : fixedSpin sigma →* (ChainMatrix (F := F) lengths)ˣ)
    (r : ℕ) (x : Fin r → K → Gbar)
    (y : Fin r → K → (ChainMatrix (F := K) lengths)ˣ)
    (c : Fin r → K) : Prop where
  radical_in_parabolic : Ubar ≤ Pbar
  spin_products : ∀ g, g ∈ Ubar ↔ ∃ t, rootWord x t = g
  orthogonal_products : ∀ v,
    v ∈ positiveOrthogonal lengths (fun s => (algebraMap F K) (a s))
      (extended_ne_zero a ha) hodd ↔ ∃ t, rootWord y t = v
  orthogonal_unique : Function.Injective (rootWord y)
  scalar_nonzero : ∀ i, c i ≠ 0
  root_cover : ∀ i t, piK (x i t) = y i (c i * t)
  radical_F_stable : ∀ g ∈ Ubar, sigma g ∈ Ubar
  cover_F_square : ∀ g, piK (sigma g) =
    MatrixGraphFrobeniusR3.coefficients (qFrobeniusEquiv F K) (piK g)
  rational_square : ∀ g : fixedSpin sigma,
    unitEmbedding (algebraMap F K) (piF g) = piK g.val

variable (lengths : S → ℕ) (a : S → F)
  (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s))
  (sigma : Gbar →* Gbar) (Pbar Ubar : Subgroup Gbar)
  (piK : Gbar →* (ChainMatrix (F := K) lengths)ˣ)
  (piF : fixedSpin sigma →* (ChainMatrix (F := F) lengths)ˣ)
  (r : ℕ) (x : Fin r → K → Gbar)
  (y : Fin r → K → (ChainMatrix (F := K) lengths)ˣ) (c : Fin r → K)
  (h : OriginalRootInput lengths a ha hodd sigma Pbar Ubar piK piF r x y c)

include h in
private theorem cover_word (t : Fin r → K) :
    piK (rootWord x t) = rootWord y (fun i => c i * t i) := by
  simp only [rootWord, map_list_prod, List.map_ofFn]
  exact congrArg List.prod (congrArg List.ofFn (funext fun i => h.root_cover i (t i)))

include h in
private theorem cover_mem (g : Gbar) (hg : g ∈ Ubar) :
    piK g ∈ positiveOrthogonal lengths (fun s => (algebraMap F K) (a s))
      (extended_ne_zero a ha) hodd := by
  obtain ⟨t, rfl⟩ := (h.spin_products g).mp hg
  exact (h.orthogonal_products _).mpr ⟨_, (cover_word lengths a ha hodd sigma
    Pbar Ubar piK piF r x y c h t).symm⟩

include h in
private theorem cover_injective (g k : Gbar) (hg : g ∈ Ubar) (hk : k ∈ Ubar)
    (he : piK g = piK k) : g = k := by
  obtain ⟨t, rfl⟩ := (h.spin_products g).mp hg
  obtain ⟨s, rfl⟩ := (h.spin_products k).mp hk
  rw [cover_word lengths a ha hodd sigma Pbar Ubar piK piF r x y c h,
    cover_word lengths a ha hodd sigma Pbar Ubar piK piF r x y c h] at he
  have ht : t = s := by
    funext i
    exact mul_left_cancel₀ (h.scalar_nonzero i)
      (congrFun (h.orthogonal_unique he) i)
  rw [ht]

include h in
private theorem cover_surjective
    (v : positiveOrthogonal lengths (fun s => (algebraMap F K) (a s))
      (extended_ne_zero a ha) hodd) : ∃ g ∈ Ubar, piK g = v.val := by
  obtain ⟨t, ht⟩ := (h.orthogonal_products v.val).mp v.property
  let s : Fin r → K := fun i => (c i)⁻¹ * t i
  refine ⟨rootWord x s, (h.spin_products _).mpr ⟨s, rfl⟩, ?_⟩
  rw [cover_word lengths a ha hodd sigma Pbar Ubar piK piF r x y c h]
  have hs : (fun i => c i * s i) = t := by
    funext i
    dsimp [s]
    rw [← mul_assoc, mul_inv_cancel₀ (h.scalar_nonzero i), one_mul]
  rw [hs, ht]

/-- The actual rational Clifford matrix on the SAME original U. -/
def radicalMap : originalU sigma Ubar →*
    positiveOrthogonal lengths a ha hodd :=
  ((piF.comp (originalU sigma Ubar).subtype).codRestrict _ (by
    intro u
    apply (embedding_positive_iff (K := K) lengths a ha hodd _).mp
    change unitEmbedding (algebraMap F K) (piF u.val) ∈ _
    rw [h.rational_square]
    exact cover_mem lengths a ha hodd sigma Pbar Ubar piK piF r x y c h
      u.val.val u.property))

/-- Root products and the SAME Frobenius square derive the fixed radical bijection. -/
theorem radicalMap_bijective : Function.Bijective
    (radicalMap lengths a ha hodd sigma Pbar Ubar piK piF r x y c h) := by
  constructor
  · intro u v huv
    apply Subtype.ext
    apply Subtype.ext
    apply cover_injective lengths a ha hodd sigma Pbar Ubar piK piF r x y c h
      u.val.val v.val.val u.property v.property
    have he : piF u.val = piF v.val := congrArg Subtype.val huv
    rw [← h.rational_square u.val, ← h.rational_square v.val, he]
  · intro v
    let vk : positiveOrthogonal lengths (fun s => (algebraMap F K) (a s))
        (extended_ne_zero a ha) hodd :=
      ⟨unitEmbedding (algebraMap F K) v.val,
        (embedding_positive_iff (K := K) lengths a ha hodd v.val).mpr v.property⟩
    obtain ⟨g, hg, hgv⟩ :=
      cover_surjective lengths a ha hodd sigma Pbar Ubar piK piF r x y c h vk
    have hfix : sigma g = g := by
      apply cover_injective lengths a ha hodd sigma Pbar Ubar piK piF r x y c h
        (sigma g) g (h.radical_F_stable g hg) hg
      rw [h.cover_F_square, hgv]
      exact (fixed_iff_exists_unit (algebraMap F K) (qFrobeniusEquiv F K)
        (qFrobeniusEquiv_apply F K) vk.val).mpr ⟨v.val, rfl⟩
    let u : originalU sigma Ubar := ⟨⟨g, hfix⟩, hg⟩
    refine ⟨u, Subtype.ext ?_⟩
    apply unitEmbedding_injective (algebraMap F K)
    change unitEmbedding (algebraMap F K) (piF u.val) =
      unitEmbedding (algebraMap F K) v.val
    rw [h.rational_square]
    exact hgv

include hodd in
private theorem original_long_chain (n : ℕ) (hn : 5 ≤ n)
    (hdim : ∑ s, lengths s = 2 * n)
    (hmult : ∀ d, (Finset.univ.filter (fun s => lengths s = d)).card ≤ 2) :
    ∃ s, 2 ≤ lengths s := by
  classical
  by_contra hlong
  have hone : ∀ s, lengths s = 1 := by
    intro s
    have hsmall : ¬2 ≤ lengths s := fun hs => hlong ⟨s, hs⟩
    obtain ⟨k, hk⟩ := hodd s
    omega
  have hcard : Fintype.card S ≤ 2 := by
    simpa [hone] using hmult 1
  have hsum : ∑ s, lengths s = Fintype.card S := by simp [hone]
  omega

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

/-- The original theta_X homomorphism, with the actual pi and GIVEN psi_p. -/
def theta (psi : AddChar (ZMod p) ℂ) : originalU sigma Ubar →* ℂˣ :=
  (OddDOriginalPrescribedPrimeThetaR58.theta p lengths a psi ha hodd).comp
    (radicalMap lengths a ha hodd sigma Pbar Ubar piK piF r x y c h)

/-- The literal manuscript formula after its actual differential/basis square. -/
theorem theta_apply (psi : AddChar (ZMod p) ℂ) (htwo : (2 : F) ≠ 0)
    (Xmatrix : ChainMatrix (F := F) lengths)
    (hX : Xmatrix = shiftOperator lengths F) (u : originalU sigma Ubar) :
    (theta lengths a ha hodd sigma Pbar Ubar piK piF r x y c h p psi u : ℂ) =
      psi (Algebra.trace (ZMod p) F (Matrix.trace
        (Xmatrix * AllCharacteristicCayleyR2.cayley (2 : F)⁻¹ (2 : F)⁻¹
          (piF u.val).val))) := by
  rw [hX]
  exact OddDOriginalPrescribedPrimeThetaR58.theta_apply p lengths a psi ha hodd htwo
    (radicalMap lengths a ha hodd sigma Pbar Ubar piK piF r x y c h u)

/-- The same prescribed theta has value field CF_p; the long chain is derived
from the original dimension and odd-part multiplicities, not assumed. -/
theorem theta_field (psi : AddChar (ZMod p) ℂ) (hpsi : psi ≠ 1)
    (htwo : (2 : F) ≠ 0) (n : ℕ) (hn : 5 ≤ n)
    (hdim : ∑ s, lengths s = 2 * n)
    (hmult : ∀ d, (Finset.univ.filter (fun s => lengths s = d)).card ≤ 2) :
    characterField (fun u =>
      (theta lengths a ha hodd sigma Pbar Ubar piK piF r x y c h p psi u : ℂ)) =
      cyclotomicField p := by
  obtain ⟨s, hs⟩ := original_long_chain lengths hodd n hn hdim hmult
  change characterField ((fun v : positiveOrthogonal lengths a ha hodd =>
    (OddDOriginalPrescribedPrimeThetaR58.theta p lengths a psi ha hodd v : ℂ)) ∘
      radicalMap lengths a ha hodd sigma Pbar Ubar piK piF r x y c h) = _
  rw [characterField_comp_eq_of_surjective _ _
    (radicalMap_bijective lengths a ha hodd sigma Pbar Ubar piK piF r x y c h).2]
  exact OddDOriginalPrescribedPrimeThetaR58.theta_field p lengths a psi hpsi
    ha hodd htwo s hs

end Feit.OddDOriginalSpinRadicalThetaR58
