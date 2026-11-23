import Feit.CliffordMultiplicityCoordinates
import Feit.ModularInvariantCliffordExtension
import Feit.CliffordCoboundaryExtension
import Feit.ProjectiveOperatorCocycle
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.PGroup

/-!+# Coprime actual restriction multiplicity constructs an extension

This is the extension-existence step of `parts/central_defect.tex`,
`fin:coprime-multiplicity`. The multiplicity is the dimension of the genuine
normal-group intertwining space. Its projective action is constructed by the
existing Clifford Hom action, and its determinant trivializes the corresponding
power of the factor. Multiplication of the cocycle identity over the actual
finite quotient trivializes the quotient-order power. Bezout then produces a
cochain and an actual representation extending the invariant simple module.

This packet does not assert the later determinant normalization, common Galois
return, centralizer equality, or a completed matched pair.
-/

noncomputable section
open scoped BigOperators

namespace Feit.CoprimeMultiplicityExtensionR2
open ProjectiveCochains ProjectiveObstruction

section Cochains
variable {Q K : Type*} [Group Q] [Field K]

/-- The determinant of actual projective matrices kills their factor to the
power of the actual matrix dimension. -/
theorem matrix_factor_pow_isCoboundary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Q → Q → Kˣ) (B : Q → (Matrix ι ι K)ˣ)
    (hB : HasMatrixFactor f (fun q => (B q : Matrix ι ι K))) :
    IsCoboundary (fun q r => f q r ^ Fintype.card ι) := by
  refine ⟨fun q => Units.map Matrix.detMonoidHom (B q), ?_⟩
  funext q r
  symm
  apply (div_eq_iff_eq_mul).mpr
  apply Units.ext
  have h := congrArg Matrix.det (hB q r)
  simpa only [Matrix.det_mul, Matrix.det_smul, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.coe_map, Matrix.coe_detMonoidHom] using h

/-- A finite quotient kills every scalar cocycle to its group-order power.
The cochain is the product of the actual cocycle values. -/
theorem cocycle_card_pow_isCoboundary [Fintype Q]
    (f : Q → Q → Kˣ) (hf : IsTwoCocycle f) :
    IsCoboundary (fun q r => f q r ^ Fintype.card Q) := by
  classical
  refine ⟨fun q => ∏ t : Q, f q t, ?_⟩
  funext q r
  have h := Finset.prod_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun t _ => hf q r t)
  have he : (∏ t : Q, f q (r * t)) = ∏ t : Q, f q t :=
    Fintype.prod_equiv (Equiv.mulLeft r) _ _ (fun _ => rfl)
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, he] at h
  dsimp [coboundary]
  symm
  apply (div_eq_iff_eq_mul).mpr
  symm
  simpa only [mul_comm] using h

/-- Coprime annihilating powers construct a literal trivializing cochain. -/
theorem isCoboundary_of_coprime_powers (f : Q → Q → Kˣ) {m n : ℕ}
    (hmn : m.Coprime n)
    (hm : IsCoboundary (fun q r => f q r ^ m))
    (hn : IsCoboundary (fun q r => f q r ^ n)) : IsCoboundary f := by
  obtain ⟨b, hb⟩ := hm
  obtain ⟨c, hc⟩ := hn
  refine ⟨fun q => b q ^ Nat.gcdA m n * c q ^ Nat.gcdB m n, ?_⟩
  funext q r
  have he : (1 : ℤ) = (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n := by
    simpa only [hmn, Nat.cast_one] using Nat.gcd_eq_gcd_ab m n
  calc
    f q r = f q r ^ ((m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n) := by
      rw [← he, zpow_one]
    _ = (f q r ^ m) ^ Nat.gcdA m n * (f q r ^ n) ^ Nat.gcdB m n := by
      rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    _ = coboundary b q r ^ Nat.gcdA m n * coboundary c q r ^ Nat.gcdB m n := by
      rw [congrFun (congrFun hb q) r, congrFun (congrFun hc q) r]
    _ = _ := by
      simp [coboundary, mul_zpow, div_eq_mul_inv,
        mul_comm, mul_left_comm, mul_assoc]

end Cochains

section ActualMultiplicity
variable {K G V W : Type*} [Field K] [IsAlgClosed K] [Group G] [Finite G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  (N : Subgroup G) [N.Normal] (ρ : Representation K N V)
  [Representation.IsIrreducible ρ]
  (hinv : ∀ g : G, Nonempty (Representation.Equiv ρ
    (ρ.comp (conjugationAction N g).toMonoidHom)))
  (σ : Representation K G W)

include hinv in
/-- An actual invariant simple normal module extends when its genuine Hom
multiplicity in the given ambient representation is coprime to the quotient
order. Neither an extension nor a projective factor is supplied as input. -/
theorem exists_extension_of_coprime_multiplicity
    (hm : (Module.finrank K (CliffordHom.Extension.Multiplicity (ρ := ρ) σ)).Coprime
      (Nat.card (G ⧸ N))) :
    ∃ τ : Representation K G V, τ.comp N.subtype = ρ := by
  let := Fintype.ofFinite (G ⧸ N)
  let : Nontrivial ρ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra K N) ρ.asModule
  let : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  let P := ModularInvariantProjective.cliffordExtension N ρ hinv
  have hf : IsTwoCocycle (fun q r => (P.factor q r)⁻¹) :=
    ProjectiveCochains.IsTwoCocycle.inv
      (ModularInvariantProjective.factor_cocycle N ρ hinv)
  have hd := matrix_factor_pow_isCoboundary _ (P.coordinateMatrices σ)
    (P.coordinateMatrices_hasMatrixFactor σ)
  have hc := cocycle_card_pow_isCoboundary _ hf
  have hcop : (Module.finrank K
      (CliffordHom.Extension.Multiplicity (ρ := ρ) σ)).Coprime
      (Fintype.card (G ⧸ N)) := by simpa only [Nat.card_eq_fintype_card] using hm
  have hi := isCoboundary_of_coprime_powers _ hcop
    (by simpa only [Fintype.card_fin] using hd) hc
  exact P.exists_representation_of_coboundary
    ((ProjectiveOperatorCocycle.isCoboundary_inv_iff P.factor).mp hi)

include hinv in
/-- The source prime-power-quotient specialization, with the multiplicity still
the dimension of the actual normal-group intertwining space. -/
theorem exists_extension_of_pGroup_coprime_multiplicity (p : ℕ)
    (hQ : IsPGroup p (G ⧸ N))
    (hm : (Module.finrank K
      (CliffordHom.Extension.Multiplicity (ρ := ρ) σ)).Coprime p) :
    ∃ τ : Representation K G V, τ.comp N.subtype = ρ := by
  obtain ⟨k, hk⟩ := hQ.exists_card_dvd_pow
  exact exists_extension_of_coprime_multiplicity N ρ hinv σ
    ((hm.pow_right k).of_dvd_right hk)

end ActualMultiplicity
end Feit.CoprimeMultiplicityExtensionR2
