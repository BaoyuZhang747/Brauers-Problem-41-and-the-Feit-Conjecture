import Feit.TypeA4PairSimpleRankOneFieldDescentR22
import Feit.FrobeniusFixedSubfieldR22

/-! The coefficient-Frobenius fixed subgroup of the same original rank-one
matrix subgroup is the subgroup generated over its canonical fixed subfield.
Both matrix values and inverse values descend literally. Algebraic closure
is not needed for this equivalence or finiteness. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairRankOneFrobeniusDescentR22
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRankOneGeneratedCellsR22
open TypeA4PairRankOneSL2EquivalenceR22 FiniteFieldFixedMatricesR3
open FrobeniusFixedSubfieldR22 MatrixGraphFrobeniusR3

attribute [local instance] rootFintype

variable (L : Type*) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
  [PerfectRing L p] (f : ℕ)

def fixedRankOne (i : Fin 8) : Subgroup (rankOneGenerated L i) :=
  (fixedUnits (I := Index) (iterateFrobeniusEquiv L p f)).comap
    (rankOneGenerated L i).subtype

def fixedEmbedding (i : Fin 8) :
    rankOneGenerated (fixedSubfield L p f) i →* fixedRankOne L p f i where
  toFun v := ⟨⟨unitEmbedding (fixedSubfield L p f).subtype v.val,
    TypeA4PairRankOneFieldDescentR22.rankOneGenerated_le_comap
      (fixedSubfield L p f).subtype i v.property⟩, by
    change coefficients (iterateFrobeniusEquiv L p f)
      (unitEmbedding (fixedSubfield L p f).subtype v.val) = _
    apply Units.ext
    ext a b
    change iterateFrobeniusEquiv L p f (v.val.val a b).val = (v.val.val a b).val
    exact (v.val.val a b).property⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_one (unitEmbedding (fixedSubfield L p f).subtype)
  map_mul' v w := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_mul (unitEmbedding (fixedSubfield L p f).subtype) v.val w.val

theorem fixedEmbedding_injective (i : Fin 8) :
    Function.Injective (fixedEmbedding L p f i) := by
  intro u v h
  apply Subtype.ext
  exact unitEmbedding_injective (fixedSubfield L p f).subtype
    (congrArg (fun x : fixedRankOne L p f i => x.val.val) h)

theorem fixedEmbedding_surjective (hf : f ≠ 0) (i : Fin 8) :
    Function.Surjective (fixedEmbedding L p f i) := by
  letI : Finite (fixedSubfield L p f) := finite_fixedSubfield L p f hf
  intro u
  have hu : coefficients (iterateFrobeniusEquiv L p f) u.val.val = u.val.val :=
    u.property
  have hv : ∀ a b, u.val.val.val a b ∈ Set.range (fixedSubfield L p f).subtype := by
    intro a b
    refine ⟨⟨u.val.val.val a b, ?_⟩, rfl⟩
    change iterateFrobeniusEquiv L p f (u.val.val.val a b) = u.val.val.val a b
    simpa only [coefficients_val, Matrix.map_apply] using
      congrArg (fun w : (Matrix Index Index L)ˣ => w.val a b) hu
  have hi : ∀ a b, u.val.val.inv a b ∈ Set.range (fixedSubfield L p f).subtype := by
    intro a b
    refine ⟨⟨u.val.val.inv a b, ?_⟩, rfl⟩
    change iterateFrobeniusEquiv L p f (u.val.val.inv a b) = u.val.val.inv a b
    simpa only [coefficients_inv, Matrix.map_apply] using
      congrArg (fun w : (Matrix Index Index L)ˣ => w.inv a b) hu
  obtain ⟨v, he⟩ := exists_unit_of_entries (fixedSubfield L p f).subtype u.val.val hv hi
  have hm : v ∈ rankOneGenerated (fixedSubfield L p f) i := by
    rw [← TypeA4PairSimpleRankOneFieldDescentR22.rankOneGenerated_comap
      (fixedSubfield L p f).subtype i]
    change unitEmbedding (fixedSubfield L p f).subtype v ∈ rankOneGenerated L i
    rw [he]
    exact u.val.property
  refine ⟨⟨v, hm⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact he

def fixedEquiv (hf : f ≠ 0) (i : Fin 8) :
    rankOneGenerated (fixedSubfield L p f) i ≃* fixedRankOne L p f i :=
  MulEquiv.ofBijective (fixedEmbedding L p f i)
    ⟨fixedEmbedding_injective L p f i, fixedEmbedding_surjective L p f hf i⟩

theorem fixedEquiv_val (hf : f ≠ 0) (i : Fin 8)
    (v : rankOneGenerated (fixedSubfield L p f) i) :
    (fixedEquiv L p f hf i v).val.val.val =
      v.val.val.map (fixedSubfield L p f).subtype := rfl

theorem fixedEquiv_inv (hf : f ≠ 0) (i : Fin 8)
    (v : rankOneGenerated (fixedSubfield L p f) i) :
    (fixedEquiv L p f hf i v).val.val.inv =
      v.val.inv.map (fixedSubfield L p f).subtype := rfl

def specialLinearEquiv (hf : f ≠ 0) (i : Fin 8) :
    Matrix.SpecialLinearGroup (Fin 2) (fixedSubfield L p f) ≃* fixedRankOne L p f i :=
  (rankOneEquiv (fixedSubfield L p f) i).symm.trans (fixedEquiv L p f hf i)

theorem finite_fixedRankOne (hf : f ≠ 0) (i : Fin 8) :
    Finite (fixedRankOne L p f i) := by
  letI : Finite (fixedSubfield L p f) := finite_fixedSubfield L p f hf
  apply Finite.of_injective
    (fun u : fixedRankOne L p f i => ((fixedEquiv L p f hf i).symm u).val.val)
  intro u v h
  apply (fixedEquiv L p f hf i).symm.injective
  apply Subtype.ext
  exact Units.ext h

end Feit.TypeA4PairRankOneFrobeniusDescentR22
