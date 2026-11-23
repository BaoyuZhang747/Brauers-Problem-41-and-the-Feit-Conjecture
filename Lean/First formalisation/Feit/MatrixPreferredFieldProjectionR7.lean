import Feit.MatrixPrimeFinitePairsR7
import Feit.StandardLinearOuterFieldProjectionR7
import Feit.StandardUnitaryOuterFieldProjectionR7

/-! Actual field projections of the preferred finite actions. The order of
our chosen field word is the ORIGINAL stabilizer's field-image order, derived
by mapping its proved generators, not assumed as an exponent equality. -/
noncomputable section
open scoped Classical
set_option quotPrecheck false
namespace Feit.MatrixPreferredFieldProjectionR7
open Matrix EmbeddedAutomorphismPairsR7

namespace Linear
open StandardLinearStabilizerImageR7 StandardLinearGraphPresentArithmeticR7
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (n p : ℕ) [Fact p.Prime]
  [CharP L p] [Algebra (ZMod p) F]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
  (hn : 3≤n)

def finiteFieldProjection : MulAut (SpecialLinearGroup (Fin n) F)→* (F≃ₐ[ZMod p]F) :=
  (StandardLinearOuterFieldProjectionR7.fieldProjection F (Fin n) p hKL (by simpa using hn)).comp
    (projection F (Fin n))

theorem coefficient_eq_word (k : ℕ) :
    finiteAction (MatrixPrimeFinitePairsR7.Linear.embedding F L n)
      (MatrixPrimeFinitePairsR7.Linear.coefficient F L n p k)=
      (StandardLinearNoGraphArithmeticR7.primeWord F (Fin n) p)^k := by
  rw [MatrixPrimeFinitePairsR7.Linear.coefficient_finite,StandardLinearNoGraphArithmeticR7.primeWord_pow]
  congr 1
  apply RingEquiv.ext
  intro x
  rw [FinitePrimeWordEmbeddingR7.primeField_apply]
  change x^(p^k)=((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F)^k) x
  rw [AlgEquiv.coe_pow,FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,ZMod.card]

theorem graph_killed : finiteFieldProjection F n p hKL hn
    (finiteAction (MatrixPrimeFinitePairsR7.Linear.embedding F L n) (MatrixPrimeFinitePairsR7.Linear.graph F L n))=1 :=
  StandardLinearOuterFieldProjectionR7.fieldProjection_graph F (Fin n) p hKL (by simpa using hn)

theorem frobenius_killed : finiteFieldProjection F n p hKL hn
    (finiteAction (MatrixPrimeFinitePairsR7.Linear.embedding F L n) (MatrixPrimeFinitePairsR7.Linear.frobenius F L n))=1 :=
  map_one _

include hKL in
 theorem coefficient_order (f : ℕ) (hq : Nat.card F=p^f)
    (chi : Irr (SpecialLinearGroup (Fin n) F))
    (hgraph : projection F (Fin n) (StandardLinearAutomorphismsR3.graph F (Fin n))∈image F (Fin n) chi) :
    let r := Nat.card (fieldImage F (Fin n) p hKL (by simpa using hn) chi)
    orderOf (finiteFieldProjection F n p hKL hn
      (finiteAction (MatrixPrimeFinitePairsR7.Linear.embedding F L n)
        (MatrixPrimeFinitePairsR7.Linear.coefficient F L n p (f/r))))=r := by
  let r := Nat.card (fieldImage F (Fin n) p hKL (by simpa using hn) chi)
  let fp := StandardLinearOuterFieldProjectionR7.fieldProjection F (Fin n) p hKL (by simpa using hn)
  obtain ⟨_,_,_,_,hgen,_,_,_⟩ := pureGraph_arithmetic F (Fin n) p hKL (by simpa using hn) f hq chi hgraph
  have hg := congrArg (fun S : Subgroup (Outer F (Fin n)) => S.map fp) hgen
  rw [StandardLinearOuterFieldProjectionR7.stabilizer_image,Subgroup.map_sup,
    MonoidHom.map_zpowers,MonoidHom.map_zpowers,StandardLinearOuterFieldProjectionR7.fieldProjection_graph,
    Subgroup.zpowers_one_eq_bot,bot_sup_eq] at hg
  have hc := congrArg (fun S : Subgroup (F≃ₐ[ZMod p]F) => Nat.card S) hg
  rw [Nat.card_zpowers] at hc
  change orderOf (finiteFieldProjection F n p hKL hn (finiteAction _
    (MatrixPrimeFinitePairsR7.Linear.coefficient F L n p (f/r))))=r
  rw [coefficient_eq_word]
  exact hc.symm
end Linear

namespace Unitary
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open SourceUnitaryActionOuterR7 StandardUnitaryStabilizerImageR7 StandardUnitaryGraphPresentArithmeticR7
variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [IsAlgClosed L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K=2) (e : K→ₐ[F]L) (n p : ℕ)
  [Fact p.Prime] [CharP L p] [Algebra (ZMod p) K]
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad n)]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]
  (hn : 3≤n)

def finiteFieldProjection : MulAut (standardSU F K hquad n)→*
    StandardUnitaryOuterFieldProjectionR7.FieldGroup F K hquad n :=
  (StandardUnitaryOuterFieldProjectionR7.fieldProjection F K hquad n).comp (projection F K hquad n)

theorem coefficient_eq_word (k : ℕ) :
    finiteAction (MatrixPrimeFinitePairsR7.Unitary.embedding F K L hquad e n)
      (MatrixPrimeFinitePairsR7.Unitary.coefficient F K L hquad e n p k)=
      (StandardUnitaryNoGraphArithmeticR7.primeWord F K hquad n p)^k := by
  rw [MatrixPrimeFinitePairsR7.Unitary.coefficient_finite,StandardUnitaryNoGraphArithmeticR7.primeWord_pow]
  rfl

theorem graph_killed : finiteFieldProjection F K hquad n
    (finiteAction (MatrixPrimeFinitePairsR7.Unitary.embedding F K L hquad e n) (MatrixPrimeFinitePairsR7.Unitary.graph F K L hquad e n))=1 :=
  StandardUnitaryOuterFieldProjectionR7.fieldProjection_graph F K hquad n

theorem frobenius_killed : finiteFieldProjection F K hquad n
    (finiteAction (MatrixPrimeFinitePairsR7.Unitary.embedding F K L hquad e n) (MatrixPrimeFinitePairsR7.Unitary.frobenius F K L hquad e n))=1 :=
  map_one _

include hKL hn in
 theorem coefficient_order (f : ℕ) (hq : Nat.card F=p^f)
    (chi : Irr (standardSU F K hquad n))
    (hgraph : projection F K hquad n (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n)∈image F K hquad n chi) :
    let r := Nat.card (fieldQuotient F K hquad n chi hgraph)
    orderOf (finiteFieldProjection F K hquad n
      (finiteAction (MatrixPrimeFinitePairsR7.Unitary.embedding F K L hquad e n)
        (MatrixPrimeFinitePairsR7.Unitary.coefficient F K L hquad e n p (f/r))))=r := by
  let r := Nat.card (fieldQuotient F K hquad n chi hgraph)
  let fp := StandardUnitaryOuterFieldProjectionR7.fieldProjection F K hquad n
  obtain ⟨_,_,_,_,hgen,_,_,_⟩ := pureGraph_arithmetic F K hquad n p hKL hn f hq chi hgraph
  have hg := congrArg (fun S : Subgroup (Outer F K hquad n) => S.map fp) hgen
  rw [MonoidHom.map_zpowers] at hg
  have hc := congrArg (fun S : Subgroup (StandardUnitaryOuterFieldProjectionR7.FieldGroup F K hquad n) => Nat.card S) hg
  rw [Nat.card_zpowers] at hc
  have hr := StandardUnitaryOuterFieldProjectionR7.fieldImage_card F K hquad n p hKL hn chi hgraph
  change Nat.card ((image F K hquad n chi).map fp)=r at hr
  rw [hr] at hc
  change orderOf (finiteFieldProjection F K hquad n (finiteAction _
    (MatrixPrimeFinitePairsR7.Unitary.coefficient F K L hquad e n p (f/r))))=r
  rw [coefficient_eq_word]
  change orderOf (fp (projection F K hquad n ((StandardUnitaryNoGraphArithmeticR7.primeWord F K hquad n p)^(f/r))))=r
  rw [map_pow,StandardUnitaryNoGraphArithmeticR7.projection_primeWord]
  exact hc.symm
end Unitary
end Feit.MatrixPreferredFieldProjectionR7
