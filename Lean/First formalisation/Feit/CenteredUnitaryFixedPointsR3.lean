import Feit.FiniteUnitaryFixedMatricesR3
import Feit.CenteredSignedDatumFrobeniusR3

/-! Exact finite signed unitary groups and their filtered subgroups as
fixed matrices of algebraic Frobenius. The Gram matrix is the already
constructed source form, and the map is the actual coefficient embedding.
The algebraic-closure endpoint constructs that embedding internally. -/

noncomputable section
namespace Feit.CenteredUnitaryFixedPointsR3
open CenteredStringHermitianR2 CenteredUnitaryCayleyR2 CenteredUnitaryFiltrationR2
open CenteredSignedDatumFrobeniusR3 FiniteFieldFixedMatricesR3 FiniteUnitaryFixedMatricesR3
open WeightedMatrixFiltrationR2 WeightedUnipotentSubgroupsR2

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
    (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

def ambientFrobenius : (SourceMatrix L lengths)ˣ ≃* (SourceMatrix L lengths)ˣ :=
  MatrixGraphFrobeniusR3.twisted (qFrobeniusEquiv F L)
    (extendedHermitianUnit F K hquad lengths e.toRingHom)

def ambientFixed : Subgroup (SourceMatrix L lengths)ˣ :=
  unitaryGroup (qFrobeniusEquiv F L)
    (extendedHermitianUnit F K hquad lengths e.toRingHom)

@[simp] theorem mem_ambientFixed (u : (SourceMatrix L lengths)ˣ) :
    u ∈ ambientFixed F K L hquad e lengths ↔
      ambientFrobenius F K L hquad e lengths u = u := Iff.rfl

theorem ambient_fixed_iff_gram (u : (SourceMatrix L lengths)ˣ) :
    ambientFrobenius F K L hquad e lengths u = u ↔
      (u.val.map (fun x => x ^ Nat.card F)).transpose *
        (hermitianForm F K hquad lengths).map e * u.val =
          (hermitianForm F K hquad lengths).map e := by
  rw [ambientFrobenius, MatrixGraphFrobeniusR3.twisted_fixed_iff_gram]
  change (u.val.map (qFrobeniusEquiv F L)).transpose *
    (hermitianForm F K hquad lengths).map e * u.val = _ ↔ _
  rw [show (⇑(qFrobeniusEquiv F L)) = (fun x => x ^ Nat.card F) from
    funext (qFrobeniusEquiv_apply F L)]
  rfl

theorem source_unitary_eq :
    unitarySubgroup F K hquad lengths =
      unitaryGroup (QuadraticFiniteFieldTraceOneR2.sigma F K hquad).toRingEquiv
        (hermitianUnit F K hquad lengths) := by
  ext u
  rw [mem_unitarySubgroup, mem_unitaryGroup,
    isHUnitary_iff_gram F K hquad lengths u.val u.isUnit]
  rfl

def unitaryFixedEquiv : unitarySubgroup F K hquad lengths ≃*
    ambientFixed F K L hquad e lengths :=
  (MulEquiv.subgroupCongr (source_unitary_eq F K hquad lengths)).trans
    (quadraticUnitaryFixedEquiv F K L hquad e (hermitianUnit F K hquad lengths)
      (hermitianForm_hermitian F K hquad lengths))

@[simp] theorem unitaryFixedEquiv_val (u : unitarySubgroup F K hquad lengths) :
    (unitaryFixedEquiv F K L hquad e lengths u).val.val = u.val.val.map e := rfl

omit [Finite F] [Algebra F K] [Algebra F L] [Algebra.IsAlgebraic F L]
    [Fintype S] [DecidableEq S] in
theorem map_mem_filtration_iff (f : K →+* L) (a : ℤ) (X : SourceMatrix K lengths) :
    X.map f ∈ filtration L (CenteredJordanSumR2.weights lengths) a ↔
      X ∈ filtration K (CenteredJordanSumR2.weights lengths) a := by
  constructor
  · intro h i j hij
    exact f.injective ((h i j hij).trans f.map_zero.symm)
  · intro h i j hij
    change f (X i j) = 0
    rw [h i j hij, map_zero]

/-- Actual fixed unitary matrices in the ambient weight filtration. -/
def ambientFilteredFixed (a : ℤ) (ha : 0 < a) : Subgroup (SourceMatrix L lengths)ˣ :=
  ambientFixed F K L hquad e lengths ⊓ unitSubgroup L (CenteredJordanSumR2.weights lengths) a ha

theorem unitEmbedding_mem_filtration_iff (a : ℤ) (ha : 0 < a)
    (u : (SourceMatrix K lengths)ˣ) :
    unitEmbedding e.toRingHom u ∈ ambientFilteredFixed F K L hquad e lengths a ha ↔
      u ∈ unitaryFiltration F K hquad lengths a ha := by
  have hfirst : unitEmbedding e.toRingHom u ∈ ambientFixed F K L hquad e lengths ↔
      u ∈ unitarySubgroup F K hquad lengths := by
    rw [source_unitary_eq F K hquad lengths]
    exact unitEmbedding_mem_iff e.toRingHom
      (QuadraticFiniteFieldTraceOneR2.sigma F K hquad).toRingEquiv
      (qFrobeniusEquiv F L) (qFrobenius_commute F K L hquad e)
      (hermitianUnit F K hquad lengths) u
  have hsecond : unitEmbedding e.toRingHom u ∈
      unitSubgroup L (CenteredJordanSumR2.weights lengths) a ha ↔
        u ∈ unitSubgroup K (CenteredJordanSumR2.weights lengths) a ha := by
    rw [mem_unitSubgroup, mem_unitSubgroup]
    have hsub : (unitEmbedding e.toRingHom u).val - 1 = (u.val - 1).map e := by
      change e.toRingHom.mapMatrix u.val - 1 = e.toRingHom.mapMatrix (u.val - 1)
      rw [map_sub, map_one]
    rw [hsub]
    exact map_mem_filtration_iff (K := K) (L := L) (lengths := lengths) e.toRingHom a _
  exact and_congr hfirst hsecond

def filteredFixedEquiv (a : ℤ) (ha : 0 < a) :
    unitaryFiltration F K hquad lengths a ha ≃*
      ambientFilteredFixed F K L hquad e lengths a ha :=
  MulEquiv.ofBijective
    (((unitEmbedding e.toRingHom).comp (unitaryFiltration F K hquad lengths a ha).subtype).codRestrict
      _ (fun u =>
        (unitEmbedding_mem_filtration_iff F K L hquad e lengths a ha u.val).mpr u.property))
    ⟨fun _ _ h => Subtype.ext (unitEmbedding_injective e.toRingHom (congrArg Subtype.val h)), by
      intro u
      let v := (unitaryFixedEquiv F K L hquad e lengths).symm ⟨u.val, u.property.1⟩
      have hv : unitEmbedding e.toRingHom v.val = u.val :=
        congrArg Subtype.val ((unitaryFixedEquiv F K L hquad e lengths).apply_symm_apply
          ⟨u.val, u.property.1⟩)
      have hvmem : v.val ∈ unitaryFiltration F K hquad lengths a ha :=
        (unitEmbedding_mem_filtration_iff F K L hquad e lengths a ha v.val).mp
          (hv ▸ u.property)
      exact ⟨⟨v.val, hvmem⟩, Subtype.ext hv⟩⟩

@[simp] theorem filteredFixedEquiv_val (a : ℤ) (ha : 0 < a)
    (u : unitaryFiltration F K hquad lengths a ha) :
    (filteredFixedEquiv F K L hquad e lengths a ha u).val.val = u.val.val.map e := rfl

def algebraicClosureUnitaryEquiv : unitarySubgroup F K hquad lengths ≃*
    ambientFixed F K (AlgebraicClosure F) hquad
      (FiniteFieldFrobeniusCayleyR2.closureEmbedding F K hquad) lengths :=
  unitaryFixedEquiv F K (AlgebraicClosure F) hquad
    (FiniteFieldFrobeniusCayleyR2.closureEmbedding F K hquad) lengths

def algebraicClosureFilteredEquiv (a : ℤ) (ha : 0 < a) :
    unitaryFiltration F K hquad lengths a ha ≃*
      ambientFilteredFixed F K (AlgebraicClosure F) hquad
        (FiniteFieldFrobeniusCayleyR2.closureEmbedding F K hquad) lengths a ha :=
  filteredFixedEquiv F K (AlgebraicClosure F) hquad
    (FiniteFieldFrobeniusCayleyR2.closureEmbedding F K hquad) lengths a ha

end Feit.CenteredUnitaryFixedPointsR3
