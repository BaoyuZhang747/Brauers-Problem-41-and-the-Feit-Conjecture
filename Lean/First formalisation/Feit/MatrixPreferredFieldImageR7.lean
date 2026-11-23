import Feit.MatrixPreferredFieldProjectionR7

/-! The preferred field generator generates the ORIGINAL stabilizer field image.
This identifies the actual subgroup, not only its cardinality. The algebraic
correcting matrices acquire no rationality from this projection. -/
noncomputable section
open scoped Classical
set_option quotPrecheck false
namespace Feit.MatrixPreferredFieldImageR7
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


include hKL in
theorem coefficient_image (f : ℕ) (hq : Nat.card F=p^f)
    (chi : Irr (SpecialLinearGroup (Fin n) F))
    (hgraph : projection F (Fin n) (StandardLinearAutomorphismsR3.graph F (Fin n))∈image F (Fin n) chi) :
    fieldImage F (Fin n) p hKL ((Fintype.card_fin n).symm ▸ hn) chi=
      Subgroup.zpowers (MatrixPreferredFieldProjectionR7.Linear.finiteFieldProjection F n p hKL hn
        (finiteAction (MatrixPrimeFinitePairsR7.Linear.embedding F L n)
          (MatrixPrimeFinitePairsR7.Linear.coefficient F L n p
            (f/Nat.card (fieldImage F (Fin n) p hKL ((Fintype.card_fin n).symm ▸ hn) chi))))) := by
  let fp := StandardLinearOuterFieldProjectionR7.fieldProjection F (Fin n) p hKL (by simpa using hn)
  obtain ⟨_,_,_,_,hgen,_,_,_⟩ := pureGraph_arithmetic F (Fin n) p hKL (by simpa using hn) f hq chi hgraph
  have hg := congrArg (fun S : Subgroup (Outer F (Fin n)) => S.map fp) hgen
  rw [StandardLinearOuterFieldProjectionR7.stabilizer_image,Subgroup.map_sup,
    MonoidHom.map_zpowers,MonoidHom.map_zpowers,StandardLinearOuterFieldProjectionR7.fieldProjection_graph,
    Subgroup.zpowers_one_eq_bot,bot_sup_eq] at hg
  rw [MatrixPreferredFieldProjectionR7.Linear.coefficient_eq_word]
  exact hg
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


include hKL hn in
theorem coefficient_image (f : ℕ) (hq : Nat.card F=p^f)
    (chi : Irr (standardSU F K hquad n))
    (hgraph : projection F K hquad n (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n)∈image F K hquad n chi) :
    StandardUnitaryOuterFieldProjectionR7.fieldImage F K hquad n chi=
      Subgroup.zpowers (MatrixPreferredFieldProjectionR7.Unitary.finiteFieldProjection F K hquad n
        (finiteAction (MatrixPrimeFinitePairsR7.Unitary.embedding F K L hquad e n)
          (MatrixPrimeFinitePairsR7.Unitary.coefficient F K L hquad e n p
            (f/Nat.card (fieldQuotient F K hquad n chi hgraph))))) := by
  let fp := StandardUnitaryOuterFieldProjectionR7.fieldProjection F K hquad n
  obtain ⟨_,_,_,_,hgen,_,_,_⟩ := pureGraph_arithmetic F K hquad n p hKL hn f hq chi hgraph
  have hg := congrArg (fun S : Subgroup (Outer F K hquad n) => S.map fp) hgen
  rw [MonoidHom.map_zpowers] at hg
  rw [MatrixPreferredFieldProjectionR7.Unitary.coefficient_eq_word]
  change (image F K hquad n chi).map fp=Subgroup.zpowers (fp
    (projection F K hquad n ((StandardUnitaryNoGraphArithmeticR7.primeWord F K hquad n p)^
      (f/Nat.card (fieldQuotient F K hquad n chi hgraph)))))
  rw [map_pow,StandardUnitaryNoGraphArithmeticR7.projection_primeWord]
  exact hg
end Unitary
end Feit.MatrixPreferredFieldImageR7
