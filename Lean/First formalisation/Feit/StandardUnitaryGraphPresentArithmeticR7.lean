import Feit.StandardUnitaryNoGraphArithmeticR7

/-! The actual field image in the SU pure-graph branch is the quotient of
E by its literal graph subgroup. Its order r0 and positive step k satisfy
k*r0=f, and the actual prime coefficient word has r0-th power equal to graph.
Both character-fixing GU compensations are derived from actual E membership.
No relation for later series-preserving corrections is asserted here. -/

noncomputable section
open scoped Classical
namespace Feit.StandardUnitaryGraphPresentArithmeticR7
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open StandardSpecialUnitaryAutomorphismsR3 StandardUnitaryOuterFactorsR7
open SourceUnitaryActionOuterR7 StandardUnitaryStabilizerImageR7
open StandardUnitaryCyclicOuterR7 StandardUnitaryNoGraphArithmeticR7
open CyclicSubgroupCanonicalGeneratorR6 QuadraticFiniteFieldTraceOneR2

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n : ℕ)

def graphSubgroup (chi : Irr (standardSU F K hquad n))
    (hgraph : projection F K hquad n (graph F K hquad n)∈image F K hquad n chi) :
    Subgroup (image F K hquad n chi) :=
  Subgroup.zpowers ⟨projection F K hquad n (graph F K hquad n),hgraph⟩

abbrev fieldQuotient (chi : Irr (standardSU F K hquad n))
    (hgraph : projection F K hquad n (graph F K hquad n)∈image F K hquad n chi) :=
  image F K hquad n chi ⧸ graphSubgroup F K hquad n chi hgraph

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

theorem graph_eq_primeWord_power (f : ℕ) (hq : Nat.card F=p^f) :
    graph F K hquad n=(primeWord F K hquad n p)^f := by
  let : Finite K := finite_extension F K hquad
  rw [primeWord_pow]
  change coefficientAutomorphism F K hquad n (sigma F K hquad).toRingEquiv=
    coefficientAutomorphism F K hquad n
      ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K)^f).toRingEquiv
  congr 1
  apply RingEquiv.ext
  intro x
  change sigma F K hquad x=((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K)^f) x
  rw [AlgEquiv.coe_pow,FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,ZMod.card,sigma_apply,hq]

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad n)]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]

include p hKL in
theorem graphSubgroup_normal (hn : 3≤n) (chi : Irr (standardSU F K hquad n))
    (hgraph : projection F K hquad n (graph F K hquad n)∈image F K hquad n chi) :
    (graphSubgroup F K hquad n chi hgraph).Normal := by
  letI := image_cyclic F K hquad n p hKL hn chi
  letI : CommGroup (image F K hquad n chi) := IsCyclic.commGroup
  infer_instance

include hKL in
theorem pureGraph_arithmetic (hn : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
    (chi : Irr (standardSU F K hquad n))
    (hgraph : projection F K hquad n (graph F K hquad n)∈image F K hquad n chi) :
    let r₀ := Nat.card (fieldQuotient F K hquad n chi hgraph)
    let k := f/r₀
    Nat.card (image F K hquad n chi)=2*r₀ ∧ r₀∣f ∧ 0<k ∧ k*r₀=f ∧
      image F K hquad n chi=Subgroup.zpowers (frobeniusClass F K hquad n p^k) ∧
      ((primeWord F K hquad n p)^k)^r₀=graph F K hquad n ∧
      (∃g : standardGU F K hquad n,
        Irr.automorphism (conjugation F K hquad n g*(primeWord F K hquad n p)^k) chi=chi) ∧
      (∃z : standardGU F K hquad n,
        Irr.automorphism (conjugation F K hquad n z*graph F K hquad n) chi=chi) := by
  let : Finite K := finite_extension F K hquad
  letI := outer_cyclic F K hquad n p hKL hn
  letI : CommGroup (Outer F K hquad n) := IsCyclic.commGroup
  letI : Finite (Outer F K hquad n) := Finite.of_surjective
    (coefficientHom F K hquad n p) (coefficientHom_surjective F K hquad n p hKL hn)
  let E := image F K hquad n chi
  let r₀ := Nat.card (fieldQuotient F K hquad n chi hgraph)
  have hc : Nat.card (Outer F K hquad n)=2*f := outer_card_two_mul F K hquad n p hKL hn f hq
  have hf : 0<f := by have := Nat.card_pos (α:=Outer F K hquad n); omega
  have hg : orderOf (⟨projection F K hquad n (graph F K hquad n),hgraph⟩ : E)=2 := by
    rw [←orderOf_injective E.subtype Subtype.coe_injective]
    exact graph_order F K hquad n p hKL hn f hq
  have hgc : Nat.card (graphSubgroup F K hquad n chi hgraph)=2 := by
    change Nat.card (Subgroup.zpowers (⟨projection F K hquad n (graph F K hquad n),hgraph⟩ : E))=2
    rw [Nat.card_zpowers,hg]
  have hcard : Nat.card E=2*r₀ := by
    have he := Subgroup.card_eq_card_quotient_mul_card_subgroup (graphSubgroup F K hquad n chi hgraph)
    rw [hgc] at he
    change Nat.card E=r₀*2 at he
    omega
  have hr₀ : 0<r₀ := by have := Nat.card_pos (α:=E); omega
  have hd : r₀∣f := by
    have he := Subgroup.card_subgroup_dvd_card E
    rw [hc,hcard] at he
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp he
  have hk : 0<f/r₀ := Nat.div_pos (Nat.le_of_dvd hf hd) hr₀
  have hkr : (f/r₀)*r₀=f := Nat.div_mul_cancel hd
  have hratio : 2*f/(2*r₀)=f/r₀ := by
    calc
      2*f/(2*r₀)=((2*r₀)*(f/r₀))/(2*r₀) := by congr 1; nlinarith [hkr]
      _=f/r₀ := Nat.mul_div_cancel_left _ (by omega)
  have hphi : orderOf (frobeniusClass F K hquad n p)=Nat.card (Outer F K hquad n) :=
    (frobeniusClass_order F K hquad n p hKL hn).trans (outer_card F K hquad n p hKL hn).symm
  have hgen := subgroup_eq_canonical_zpowers (Outer F K hquad n)
    (frobeniusClass F K hquad n p) hphi E
  rw [hc,hcard,hratio] at hgen
  refine ⟨hcard,hd,hk,hkr,hgen,?_,?_,?_⟩
  · rw [←pow_mul,hkr,←graph_eq_primeWord_power F K hquad n p f hq]
  · apply (image_mem_iff_compensated F K hquad n hKL hn chi
      ((primeWord F K hquad n p)^(f/r₀))).mp
    rw [map_pow,projection_primeWord]
    exact (congrArg (fun S : Subgroup (Outer F K hquad n) =>
      frobeniusClass F K hquad n p^(f/r₀)∈S) hgen).mpr (Subgroup.mem_zpowers _)
  · exact (pure_graph_mem_iff F K hquad n hKL hn chi).mp hgraph

end Feit.StandardUnitaryGraphPresentArithmeticR7
