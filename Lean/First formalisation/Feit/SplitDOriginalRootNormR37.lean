import Feit.TrialityUnipotentEvenNormR33

/-! The current split-D ordered root product and its SAME trace-one parameter.
The literal pinned subsystem map is structural input; no carrier or line is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.SplitDOriginalRootNormR37
open Matrix FieldPrimeCyclicTwelveMatricesR32 TrialityUnipotentMatricesR33
  TrialityUnipotentNormCarrierR32 FiniteTorusNormR3
open scoped MatrixGroups

theorem ordered_root_product {k : Type*} [Field k] :
    @Mul.mul (SL(3, k)) inferInstance
      ⟨!![1, 1, 0; 0, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩
      ⟨!![1, 0, 0; 0, 1, 1; 0, 0, 1], by simp [Matrix.det_fin_three]⟩ =
        charTwoUnipotent (1 : k) := by
  apply Subtype.ext
  change (!![1, 1, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) k) *
    !![1, 0, 0; 0, 1, 1; 0, 0, 1] = !![1, 1, 1; 0, 1, 1; 0, 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_fin_three]

private theorem word_power_from_norm
    {S T : Type*} [Group S] [Finite S] [CommGroup T]
    (phi : MulAut S) (psi : MulAut T) (e : T →* S)
    (he : ∀ t, e (psi t) = phi (e t)) (c : T) (f : ℕ)
    (hphi : orderOf phi = f) (z : T) (v : S)
    (hc : normProduct psi f c = z) (hv : e z = v) :
    word phi (e c) ^ f = SemidirectProduct.inl v := by
  exact (word_power phi psi e he c f hphi).trans
    (congrArg (fun s : S =>
      (SemidirectProduct.inl s : CyclicAutomorphismAmbient.Ambient phi))
      ((congrArg e hc).trans hv))

theorem exists_same_root_norm
    {k S Gamma : Type*} [Field k] [Finite k] [CharP k 2] [Algebra (ZMod 2) k]
    [Group S] [Finite S] [Group Gamma]
    (iota : SL(3, k) →* S) (hiota : Function.Injective iota)
    (phi : MulAut S)
    (he : ∀ M, phi (iota M) = iota (SpecialLinearGroup.map
      (TrialityUnipotentEvenNormR33.sigma (F := ZMod 2) (k := k)).toRingHom M))
    (graph : Gamma →* MulAut S) (hgraph : ∀ g M, graph g (iota M) = iota M)
    (f : ℕ) (hf : Module.finrank (ZMod 2) k = f) (hphi : orderOf phi = f) :
    let u := iota (charTwoUnipotent (1 : k))
    let e := iota.comp additiveHom
    ∃ c : Multiplicative k,
      normProduct (TrialityUnipotentEvenNormR33.psi (F := ZMod 2)) f c =
        Multiplicative.ofAdd (1 : k) ∧
      orderOf u = 4 ∧ phi u = u ∧ (∀ g, graph g u = u) ∧
      (∀ t, Commute (e t) u) ∧ e (Multiplicative.ofAdd (1 : k)) = u ^ 2 ∧
      (∀ g, graph g (e c) = e c) ∧
      word phi (e c) ^ f = SemidirectProduct.inl (u ^ 2) := by
  dsimp only
  let u := iota (charTwoUnipotent (1 : k))
  let e := iota.comp additiveHom
  have hmat : charTwoUnipotent (1 : k) =
      charTwoUnipotent (0 : k) * additiveMatrix (1 : k) := by
    apply Subtype.ext
    change (!![1, 1, 1; 0, 1, 1; 0, 0, 1] : Matrix (Fin 3) (Fin 3) k) =
      !![1, 1, 0; 0, 1, 1; 0, 0, 1] * !![1, 0, 1; 0, 1, 0; 0, 0, 1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_fin_three]
  have hu : u = iota (charTwoUnipotent (0 : k)) * e (Multiplicative.ofAdd (1 : k)) := by
    change iota (charTwoUnipotent (1 : k)) = _
    rw [hmat, map_mul]
    rfl
  have old := original_even iota hiota phi
    (TrialityUnipotentEvenNormR33.sigma (F := ZMod 2) (k := k)) he
  have he1 : phi (e (Multiplicative.ofAdd (1 : k))) = e (Multiplicative.ofAdd (1 : k)) := by
    change phi (iota (additiveMatrix 1)) = iota (additiveMatrix 1)
    rw [he, additiveMatrix_map, map_one]
  have hfu : phi u = u := by
    rw [hu, map_mul, old.2.1, he1]
  have hcomm : ∀ t, Commute (e t) u := by
    intro t
    rw [hu]
    exact (old.2.2.1 t).mul_right ((Commute.all t (Multiplicative.ofAdd (1 : k))).map e)
  have hz : e (Multiplicative.ofAdd (1 : k)) = u ^ 2 := by
    change iota (additiveMatrix 1) = iota (charTwoUnipotent (1 : k)) ^ 2
    rw [← map_pow]
    apply congrArg iota
    apply Subtype.ext
    exact (charTwo_square (1 : k)).symm
  obtain ⟨c, hc⟩ := TrialityUnipotentEvenNormR33.exists_trace_one_norm (F := ZMod 2) (k := k)
  rw [hf] at hc
  have hpower : word phi (e c) ^ f = SemidirectProduct.inl (u ^ 2) := by
    exact word_power_from_norm (T := Multiplicative k) phi
      (TrialityUnipotentEvenNormR33.psi (F := ZMod 2)) e old.2.2.2.1 c f hphi
      (Multiplicative.ofAdd (1 : k)) (u ^ 2) hc hz
  exact ⟨c, hc, (orderOf_injective iota hiota _).trans (charTwo_order 1),
    hfu, fun g => hgraph g _, hcomm, hz, fun g => hgraph g _, hpower⟩

end Feit.SplitDOriginalRootNormR37
