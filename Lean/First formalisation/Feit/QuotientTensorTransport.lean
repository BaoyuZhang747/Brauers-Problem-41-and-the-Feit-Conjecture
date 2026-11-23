import Feit.MixedTensorFixedness

/-!
# Explicit change of acting group in tensor packets

All normal representations, matrices, factors and quotient parameters are
retained. Only the acting group is transported through a specified group
equivalence. Coefficient and domain return equations transport literally.
-/

noncomputable section

namespace Feit.MatchedTensorCompositum

open Feit.ProjectiveCochains Feit.MatchedTensorFixedness Feit.ProjectiveTensor

variable {K Q κ : Type*} [Field K] [Group Q] [Fintype κ] [DecidableEq κ]
  {τ : K →+* ℂ} {f : Q → Q → Kˣ} {B : Q → (Matrix κ κ K)ˣ}
  {hB : HasMatrixFactor (fun q r => (f q r)⁻¹) (fun q => (B q : Matrix κ κ K))}

namespace QuotientTensorSystem

variable {G H N ι : Type*} [Group G] [Finite G] [Group H] [Finite H]
  [Monoid N] [Fintype ι] [DecidableEq ι]

/-- Pullback changes the acting group without changing the normal module or
the quotient factor system. Irreducibility is transported, not assumed anew. -/
def pullbackEquiv (S : QuotientTensorSystem τ f B hB G N ι) (e : H ≃* G) :
    QuotientTensorSystem τ f B hB H N ι where
  quotient := S.quotient.comp e.toMonoidHom
  quotient_surjective := S.quotient_surjective.comp e.surjective
  normalEmbedding := e.symm.toMonoidHom.comp S.normalEmbedding
  quotient_normal n := by simpa using S.quotient_normal n
  normalRepresentation := S.normalRepresentation
  normal_irreducible := S.normal_irreducible
  projective h := S.projective (e h)
  factor h k := by simpa using S.factor (e h) (e k)
  normal_restriction n := by simpa using S.normal_restriction n
  tensor_irreducible := by
    have hi := (Feit.isIrreducible_comp_iff_of_surjective
      (mappedTensorRepresentation τ (fun g h => f (S.quotient g) (S.quotient h))
        S.projective (fun g => B (S.quotient g)) S.factor
        (matrixFactor_comap S.quotient (fun q r => (f q r)⁻¹)
          (fun q => (B q : Matrix κ κ K)) hB)) e.toMonoidHom e.surjective).mpr
      S.tensor_irreducible
    exact hi

@[simp] theorem pullbackEquiv_tensorTrace
    (S : QuotientTensorSystem τ f B hB G N ι) (e : H ≃* G) (h : H) :
    (S.pullbackEquiv e).tensorTrace h = S.tensorTrace (e h) := rfl

end QuotientTensorSystem

namespace PairedReturn

variable {G H H' N M ι ν : Type*}
  [Group G] [Finite G] [Group H] [Finite H] [Group H'] [Finite H']
  [Monoid N] [Monoid M] [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {S : QuotientTensorSystem τ f B hB G N ι}
  {T : QuotientTensorSystem τ f B hB H M ν} {σ : K ≃+* K}

def pullbackLower (R : PairedReturn S T σ) (e : H' ≃* H) :
    PairedReturn S (T.pullbackEquiv e) σ where
  cochain := R.cochain
  cochain_one := R.cochain_one
  upperConjugator := R.upperConjugator
  lowerConjugator := R.lowerConjugator
  upper_return := R.upper_return
  lower_return h := R.lower_return (e h)

end PairedReturn
end Feit.MatchedTensorCompositum

namespace Feit.MixedTensorFixedness.PairedDomainReturn

open Feit.ProjectiveCochains Feit.MatchedTensorCompositum

variable {K Q κ : Type*} [Field K] [Group Q] [Fintype κ] [DecidableEq κ]
  {τ : K →+* ℂ} {f : Q → Q → Kˣ} {B : Q → (Matrix κ κ K)ˣ}
  {hB : HasMatrixFactor (fun q r => (f q r)⁻¹) (fun q => (B q : Matrix κ κ K))}
  {G H H' N M ι ν : Type*}
  [Group G] [Finite G] [Group H] [Finite H] [Group H'] [Finite H']
  [Monoid N] [Monoid M] [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {S : QuotientTensorSystem τ f B hB G N ι}
  {T : QuotientTensorSystem τ f B hB H M ν}

/-- The lower domain automorphism is conjugated through the actual group
identification; the common quotient action and cochain stay the same. -/
def pullbackLower (R : PairedDomainReturn S T) (e : H' ≃* H) :
    PairedDomainReturn S (T.pullbackEquiv e) where
  quotientAction := R.quotientAction
  cochain := R.cochain
  cochain_one := R.cochain_one
  upperDomain := R.upperDomain
  lowerDomain := (e.trans R.lowerDomain).trans e.symm
  upper_quotient := R.upper_quotient
  lower_quotient h := by
    change T.quotient (e (e.symm (R.lowerDomain (e h)))) =
      R.quotientAction (T.quotient (e h))
    rw [e.apply_symm_apply]
    exact R.lower_quotient (e h)
  upper_normal := R.upper_normal
  lower_normal m := by
    change e.symm (R.lowerDomain (e (e.symm (T.normalEmbedding m)))) =
      e.symm (T.normalEmbedding m)
    rw [e.apply_symm_apply, R.lower_normal]
  upper_return := R.upper_return
  lower_return h := by
    change (T.projective (e (e.symm (R.lowerDomain (e h)))) : Matrix ν ν K) =
      (R.cochain (T.quotient (e h)) : K) • (T.projective (e h) : Matrix ν ν K)
    rw [e.apply_symm_apply]
    exact R.lower_return (e h)

@[simp] theorem pullbackLower_upperDomain (R : PairedDomainReturn S T) (e : H' ≃* H) :
    (R.pullbackLower e).upperDomain = R.upperDomain := rfl

@[simp] theorem pullbackLower_lowerDomain_apply
    (R : PairedDomainReturn S T) (e : H' ≃* H) (h : H') :
    (R.pullbackLower e).lowerDomain h = e.symm (R.lowerDomain (e h)) := rfl

end Feit.MixedTensorFixedness.PairedDomainReturn
