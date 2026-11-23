import Feit.CoprimeMultiplicityExtensionR2

/-! The determinant step in cla:virtual-field-model. An integer combination
of the dimensions of the actual normal-group Hom spaces equal to one
trivializes the factor of a constructed Clifford extension over its given
field. The original representation carrier is retained. Construction of
that extension from the absolutely irreducible number-field model is a
separate predecessor, not a new published input. -/
noncomputable section
open scoped BigOperators
namespace Feit.VirtualMultiplicityDeterminantR12
open ProjectiveCochains ProjectiveObstruction

section Cochains
variable {Q K I : Type*} [Group Q] [Field K] [Fintype I]

theorem isCoboundary_of_integer_combination (f : Q → Q → Kˣ)
    (d : I → ℕ) (a : I → ℤ)
    (h : ∑ i, a i * (d i : ℤ) = 1)
    (hf : ∀ i, IsCoboundary (fun q r => f q r ^ d i)) :
    IsCoboundary f := by
  classical
  choose b hb using hf
  refine ⟨fun q => ∏ i, b i q ^ a i, ?_⟩
  funext q r
  symm
  calc
    coboundary (fun q => ∏ i, b i q ^ a i) q r =
        ∏ i, (coboundary (b i) q r) ^ a i := by
      simp only [coboundary, mul_zpow, div_zpow,
        Finset.prod_mul_distrib, Finset.prod_div_distrib]
    _ = ∏ i, (f q r ^ d i) ^ a i := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [← congrFun (congrFun (hb i) q) r]
    _ = (f q r) ^ (∑ i, a i * (d i : ℤ)) := by
      have hp (s : Finset I) :
          (∏ i ∈ s, (f q r ^ d i) ^ a i) =
            (f q r) ^ (∑ i ∈ s, a i * (d i : ℤ)) := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          simp only [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]
          rw [← zpow_natCast, ← zpow_mul, mul_comm (d i : ℤ) (a i)]
      exact hp Finset.univ
    _ = f q r := by rw [h, zpow_one]
end Cochains

section ActualHom
variable {K A V I : Type*} [Field K] [Group A] [Fintype I]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (N : Subgroup A) [N.Normal] (R : Representation K N V)
  (P : CliffordHom.Extension N R)
  (W : I → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
  [∀ i, FiniteDimensional K (W i)]
  (S : ∀ i, Representation K A (W i)) (a : I → ℤ)

theorem factor_isCoboundary
    (h : ∑ i, a i * (Module.finrank K
      (CliffordHom.Extension.Multiplicity (ρ := R) (S i)) : ℤ) = 1) :
    IsCoboundary P.factor := by
  apply (ProjectiveOperatorCocycle.isCoboundary_inv_iff P.factor).mp
  apply isCoboundary_of_integer_combination (fun q r => (P.factor q r)⁻¹)
    (fun i => Module.finrank K
      (CliffordHom.Extension.Multiplicity (ρ := R) (S i))) a h
  intro i
  simpa only [Fintype.card_fin] using
    (CoprimeMultiplicityExtensionR2.matrix_factor_pow_isCoboundary
      (fun q r => (P.factor q r)⁻¹) (P.coordinateMatrices (S i))
      (P.coordinateMatrices_hasMatrixFactor (S i)))

include P in
theorem exists_extension
    (h : ∑ i, a i * (Module.finrank K
      (CliffordHom.Extension.Multiplicity (ρ := R) (S i)) : ℤ) = 1) :
    ∃ T : Representation K A V, T.comp N.subtype = R :=
  P.exists_representation_of_coboundary
    (factor_isCoboundary N R P W S a h)
end ActualHom
end Feit.VirtualMultiplicityDeterminantR12
