import Feit.CyclicPairProjectorTransportR20

/-! Matrix coordinates distinguish the SAME actual pair-component projectors.
Their all-ambient transport therefore identifies the off-diagonal projector
centralizer with the literal square subgroup. Constituent inertia is separate. -/

noncomputable section
open scoped TensorProduct
namespace Feit.CyclicPairProjectorStabilizerR20
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open SourceHeckeCornerR2 RationalHeckeCornerR2 MatrixComponentRangeR14

variable {H ι : Type*} [Ring H] [Algebra ℚ H] [Fintype ι] [DecidableEq ι]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (eA : H ≃ₐ[ℚ] ∀ i, Matrix (n i) (n i) ℚ)
  {K G V : Type*} [Field K] [CharZero K] [Group G]
  [AddCommGroup V] [Module K V] (ρ : Representation K G V)
  (α : K ⊗[ℚ] (H ⊗[ℚ] H) ≃ₐ[K] Representation.IntertwiningMap ρ ρ)

local notation "pn" => (fun p : ι × ι => n (Prod.fst p) × n (Prod.snd p))
local notation "ET" => SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
local notation "Φ" => matrixDecomposition pn (ET) ρ α

/-- One actual nonzero matrix coordinate distinguishes its original block. -/
theorem projector_eq_iff (i j : ι) (xi : n i) (xj : n j) (q : ι × ι) :
    (component pn ρ (Φ) q 1).toLinearMap =
        (component pn ρ (Φ) (i, j) 1).toLinearMap ↔ q = (i, j) := by
  constructor
  · intro h
    have he : component pn ρ (Φ) q 1 = component pn ρ (Φ) (i, j) 1 :=
      Representation.IntertwiningMap.ext h
    have hp : (Pi.single q 1 : ∀ p : ι × ι, Matrix (pn p) (pn p) K) =
        Pi.single (i, j) 1 := by
      generalize (Φ) = φ at he
      exact φ.injective he
    have hv := congrArg (fun z : ∀ p, Matrix (pn p) (pn p) K =>
      z (i, j) (xi, xj) (xi, xj)) hp
    by_contra hq
    simpa [hq, Ne.symm hq] using hv
  · intro hq
    subst q
    rfl

variable (φ : MulAut G) (htwo : 2 ∣ orderOf φ)
  (E : Representation K (Ambient φ) V)
  (hrest : ∀ g, E (SemidirectProduct.inl g) = ρ g) (R : Hˣ)
  (hact : ∀ x y : H,
    (E.asGroupHom (generatorElement φ)).val *
        (image ρ α (x ⊗ₜ[ℚ] y)).toLinearMap *
        (E.asGroupHom (generatorElement φ)).inv =
      (image ρ α (y ⊗ₜ[ℚ] (R.val * x * R.inv))).toLinearMap)

include hrest hact in
theorem commute_iff_pair_fixed (i j : ι) (xi : n i) (xj : n j) (a : Ambient φ) :
    Commute (E a) (component pn ρ (Φ) (i, j) 1).toLinearMap ↔
      CyclicPairSwapActionR20.action ι φ htwo a (i, j) = (i, j) := by
  have hmove := CyclicPairProjectorTransportR20.projector_conjugate
    n eA φ htwo ρ α E hrest R hact a i j
  constructor
  · intro hcomm
    have hfix : E a * (component pn ρ (Φ) (i, j) 1).toLinearMap * E a⁻¹ =
        (component pn ρ (Φ) (i, j) 1).toLinearMap := by
      rw [hcomm.eq, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    exact (projector_eq_iff n eA ρ α i j xi xj _).mp (hmove.symm.trans hfix)
  · intro hpair
    rw [hpair] at hmove
    have h := congrArg (fun x : Module.End K V => x * E a) hmove
    apply (commute_iff_eq _ _).mpr
    simpa only [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] using h

include hrest hact htwo in
/-- For unequal labels the original projector commutes exactly on the square subgroup. -/
theorem commute_iff_square (i j : ι) (xi : n i) (xj : n j) (hne : i ≠ j)
    (a : Ambient φ) :
    Commute (E a) (component pn ρ (Φ) (i, j) 1).toLinearMap ↔
      a ∈ CyclicSquareAmbientR19.squareSubgroup φ := by
  exact (commute_iff_pair_fixed n eA ρ α φ htwo E hrest R hact i j xi xj a).trans
    (CyclicPairSwapActionR20.fixed_iff_square ι φ htwo i j hne a)

end Feit.CyclicPairProjectorStabilizerR20
