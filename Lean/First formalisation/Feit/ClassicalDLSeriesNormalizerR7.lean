import Feit.ClassicalBlockDLEquivarianceInterfaceR7
import Feit.ClassicalRationalSeriesConjugacyInterfaceR7

/-! A fixed actual character forces preservation of its whole rational series.
The exact old partition, conjugacy and equivariance clauses are registered
separately. The resulting normalizer lies in the actual lower block group,
in the SL/SU ambient group. No finite-normalizer substitution is made. -/

noncomputable section
namespace Feit.ClassicalDLSeriesNormalizerR7
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalRationalSeriesConjugacyInterfaceR7 GeneralLinearWeightCentralizerR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : PublishedSource F L p psi)
  (hPartition : RationalSeriesPartitionInput p psi U)
  (hConjugacy : RationalSeriesConjugacyInput F L p psi U)
  (hEquivariance : SeriesEquivarianceInput p psi U)

include hclosed hp hchar hPartition hConjugacy hEquivariance in
theorem fixed_character_preserves_series (D : BlockDatum F L)
    (A : PairedBlockAction F L p D) (lower : Bool)
    (s : rationalDual F L D lower) (hs : semisimple F L D s.val)
    (ht : semisimple F L D ((A.dualAction lower).symm s).val)
    (beta : Irr (rationalGroup F L D lower))
    (hbeta : beta∈series p psi U D lower s)
    (hfixed : Irr.automorphism (A.primalAction lower) beta=beta) :
    ∀ gamma : Irr (rationalGroup F L D lower),
      gamma∈series p psi U D lower s ↔
        Irr.automorphism (A.primalAction lower) gamma∈series p psi U D lower s := by
  have hbt : beta∈series p psi U D lower ((A.dualAction lower).symm s) := by
    have h := (hEquivariance D A lower s hs beta).mp hbeta
    rwa [hfixed] at h
  have hc := ((hPartition D lower).2 s ((A.dualAction lower).symm s) hs ht).mp
    ⟨beta,hbeta,hbt⟩
  have he := hConjugacy D lower s ((A.dualAction lower).symm s) hs ht hc
  intro gamma
  have h := hEquivariance D A lower s hs gamma
  rwa [←he] at h

variable (hNormalizer : OrdinarySeriesNormalizerInput p psi U)

include hclosed hp hchar hPartition hConjugacy hEquivariance hNormalizer in
theorem fixed_normalizer_mem (D : BlockDatum F L)
    (s : rationalDual F L D true) (hs : semisimple F L D s.val)
    (hC : fullCentralizerContained F L D s)
    (hCA : fullAlgebraicCentralizerContained F L D s)
    (g : rationalGroup F L D false) (A : PairedBlockAction F L p D)
    (hsquare : ∀m,(A.primalAction true m).val=g.val*m.val*g.val⁻¹)
    (hnorm : algebraicallyNormalizes (F:=F) (L:=L) D g)
    (ht : semisimple F L D ((A.dualAction true).symm s).val)
    (beta : Irr (rationalGroup F L D true))
    (hbeta : beta∈series p psi U D true s)
    (hfixed : Irr.automorphism (A.primalAction true) beta=beta) :
    g.val∈centralizer (Fin D.n) D.weight L := by
  apply (hNormalizer D s hs hC hCA g (A.primalAction true) hsquare hnorm).mp
  exact fixed_character_preserves_series F L p psi U hPartition hConjugacy hEquivariance
    D A true s hs ht beta hbeta hfixed

include hclosed hp hchar hPartition hConjugacy hEquivariance hNormalizer in
theorem fixed_normalizer_iff (D : BlockDatum F L)
    (s : rationalDual F L D true) (hs : semisimple F L D s.val)
    (hC : fullCentralizerContained F L D s)
    (hCA : fullAlgebraicCentralizerContained F L D s)
    (g : rationalGroup F L D false) (A : PairedBlockAction F L p D)
    (hsquare : ∀m,(A.primalAction true m).val=g.val*m.val*g.val⁻¹)
    (hnorm : algebraicallyNormalizes (F:=F) (L:=L) D g)
    (ht : semisimple F L D ((A.dualAction true).symm s).val)
    (beta : Irr (rationalGroup F L D true))
    (hbeta : beta∈series p psi U D true s) :
    Irr.automorphism (A.primalAction true) beta=beta ↔
      g.val∈centralizer (Fin D.n) D.weight L := by
  constructor
  · exact fixed_normalizer_mem F L p psi U hPartition hConjugacy hEquivariance hNormalizer
      D s hs hC hCA g A hsquare hnorm ht beta hbeta
  · intro hg
    let m : rationalGroup F L D true := ⟨g.val,⟨g.property,hg⟩⟩
    apply (Irr.automorphism_eq_self_iff _ beta).mpr
    intro y
    have he : A.primalAction true y=m*y*m⁻¹ := Subtype.ext (hsquare y)
    rw [he]
    exact beta.apply_conj y m

end Feit.ClassicalDLSeriesNormalizerR7
