import Feit.StandardLinearGraphFieldOuterR7
import Feit.LinearNoGraphGeneratorR6

/-! Canonical prime-field words for the ACTUAL SL character-stabilizer image.
The finite graph-field model is identified with the actual quotient, sending
its two literal generators to graph and prime Frobenius. Excluding the actual
pure graph derives cyclicity, the field divisor, the parity condition, and
an actual GL compensation fixing the original character. -/

noncomputable section
open scoped Classical
namespace Feit.StandardLinearNoGraphArithmeticR7
open Matrix StandardLinearAutomorphismsR3 StandardLinearOuterFactorsR7
open StandardLinearStabilizerImageR7 StandardLinearGraphFieldOuterR7

variable (F I : Type) [Field F] [Finite F] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

def primeWord : MulAut (SpecialLinearGroup I F) :=
  LinearCoefficientAutomorphismsR3.specialLinear
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F).toRingEquiv

theorem coefficients_pow (tau : F ≃ₐ[ZMod p] F) (k : ℕ) :
    (LinearCoefficientAutomorphismsR3.specialLinear tau.toRingEquiv : MulAut (SpecialLinearGroup I F))^k=
      LinearCoefficientAutomorphismsR3.specialLinear (tau^k).toRingEquiv := by
  induction k with
  | zero =>
    change 1=LinearCoefficientAutomorphismsR3.specialLinear (RingEquiv.refl F)
    exact (coefficients_refl F I).symm
  | succ k ih => rw [pow_succ,ih,coefficients_comp]; rfl

theorem primeWord_pow (k : ℕ) : (primeWord F I p)^k=
    LinearCoefficientAutomorphismsR3.specialLinear
      ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F)^k).toRingEquiv :=
  coefficients_pow F I p (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F) k

theorem prime_degree (f : ℕ) (hq : Nat.card F=p^f) : Module.finrank (ZMod p) F=f := by
  apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
  calc
    p^Module.finrank (ZMod p) F=Nat.card F := by
      simpa only [Nat.card_zmod] using (Module.natCard_eq_pow_finrank (K:=ZMod p) (V:=F)).symm
    _=p^f := hq

theorem frobenius_generates (tau : F ≃ₐ[ZMod p] F) :
    tau∈Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F) := by
  obtain ⟨r,hr⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) F).2 tau
  rw [←hr]
  exact Subgroup.npow_mem_zpowers _ _

def fieldEquiv (f : ℕ) (hq : Nat.card F=p^f) : Multiplicative (ZMod f) ≃* (F ≃ₐ[ZMod p] F) :=
  zmodMulEquivOfGenerator (frobenius_generates F p)
    ((IsGalois.card_aut_eq_finrank (ZMod p) F).trans (prime_degree F p f hq))

theorem fieldEquiv_generator (f : ℕ) (hq : Nat.card F=p^f) :
    fieldEquiv F p f hq (Multiplicative.ofAdd (1:ZMod f))=
      FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F :=
  zmodMulEquivOfGenerator_apply_ofAdd_one _ _

variable (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (SpecialLinearGroup I F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F I)]

def wordEquiv (hn : 3≤Fintype.card I) (f : ℕ) (hq : Nat.card F=p^f) :
    LinearGraphFieldWordsR6.Outer f ≃* Outer F I :=
  (MulEquiv.prodCongr (MulEquiv.refl (Multiplicative (ZMod 2))) (fieldEquiv F p f hq)).trans
    (outerEquiv F I p hKL hn)

theorem wordEquiv_graph (hn : 3≤Fintype.card I) (f : ℕ) (hq : Nat.card F=p^f) :
    wordEquiv F I p hKL hn f hq (LinearGraphFieldWordsR6.graph f)=projection F I (graph F I) := by
  change outerHom F I p (Multiplicative.ofAdd (1:ZMod 2),fieldEquiv F p f hq 1)=_
  rw [(fieldEquiv F p f hq).map_one,outerHom_graph]

theorem wordEquiv_field (hn : 3≤Fintype.card I) (f : ℕ) (hq : Nat.card F=p^f) :
    wordEquiv F I p hKL hn f hq (LinearGraphFieldWordsR6.field f)=projection F I (primeWord F I p) := by
  change outerHom F I p (1,fieldEquiv F p f hq (Multiplicative.ofAdd (1:ZMod f)))=_
  rw [fieldEquiv_generator,outerHom_field]
  rfl

theorem wordEquiv_word (hn : 3≤Fintype.card I) (f : ℕ) (hq : Nat.card F=p^f) (d k : ℕ) :
    wordEquiv F I p hKL hn f hq (LinearGraphFieldWordsR6.word f d k)=
      projection F I (graph F I)^d*projection F I (primeWord F I p)^k := by
  rw [LinearGraphFieldWordsR6.word,map_mul,map_pow,map_pow,wordEquiv_graph,wordEquiv_field]

include hKL in
theorem outer_card_two_mul (hn : 3≤Fintype.card I) (f : ℕ) (hq : Nat.card F=p^f) :
    Nat.card (Outer F I)=2*f :=
  (outer_card F I p hKL hn).trans (congrArg (fun d : ℕ => 2*d) (prime_degree F p f hq))

include hKL in
theorem noGraph_arithmetic (hn : 3≤Fintype.card I) (f : ℕ) (hq : Nat.card F=p^f)
    (chi : Irr (SpecialLinearGroup I F))
    (hno : projection F I (graph F I)∉image F I chi) :
    let r := Nat.card (image F I chi)
    let k := f/r
    IsCyclic (image F I chi) ∧ r∣f ∧ 0<k ∧ k*r=f ∧
    ∃d : ℕ,d≤1 ∧ Even (d*r) ∧
      image F I chi=Subgroup.zpowers (projection F I (graph F I)^d*projection F I (primeWord F I p)^k) ∧
      ∃g : GeneralLinearGroup I F,
        Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*
          ((graph F I)^d*(primeWord F I p)^k)) chi=chi := by
  let e := wordEquiv F I p hKL hn f hq
  let E := (image F I chi).comap e.toMonoidHom
  have hf : 0<f := by
    have hc : 1<Nat.card F := Finite.one_lt_card
    by_contra h
    have : f=0 := by omega
    rw [this,pow_zero] at hq
    omega
  have hmap : E.map e.toMonoidHom=image F I chi :=
    Subgroup.map_comap_eq_self_of_surjective e.surjective _
  have hcard : Nat.card E=Nat.card (image F I chi) :=
    (Nat.card_congr (e.subgroupMap E).toEquiv).trans
      (congrArg (fun H : Subgroup (Outer F I) => Nat.card H) hmap)
  have hnoE : LinearGraphFieldWordsR6.graph f∉E := by
    intro h
    apply hno
    change e (LinearGraphFieldWordsR6.graph f)∈image F I chi at h
    simpa only [e,wordEquiv_graph] using h
  have hcyc : IsCyclic (image F I chi) := by
    letI := LinearGraphFieldWordsR6.subgroup_cyclic f E hnoE
    let eE := (e.subgroupMap E).trans (MulEquiv.subgroupCongr hmap)
    exact isCyclic_of_surjective eE.toMonoidHom eE.surjective
  have hdiv := LinearGraphFieldWordsR6.subgroup_card_dvd f E hnoE
  have hstep := LinearNoGraphGeneratorR6.step_relations f hf E hnoE
  obtain ⟨d,hd,hgen,ho,hpar⟩ := LinearNoGraphGeneratorR6.generator f hf E hnoE
  have hgen' := congrArg (fun H : Subgroup (LinearGraphFieldWordsR6.Outer f) => H.map e.toMonoidHom) hgen
  rw [hmap,MonoidHom.map_zpowers] at hgen'
  change image F I chi=Subgroup.zpowers
    (wordEquiv F I p hKL hn f hq (LinearGraphFieldWordsR6.word f d (f/Nat.card E))) at hgen'
  rw [wordEquiv_word,hcard] at hgen'
  rw [hcard] at hdiv hstep hpar
  refine ⟨hcyc,hdiv,hstep.1,hstep.2.2.1,d,hd,hpar,hgen',?_⟩
  have hm : projection F I (graph F I)^d*projection F I (primeWord F I p)^(f/Nat.card (image F I chi))∈image F I chi := by
    exact (congrArg (fun H : Subgroup (Outer F I) =>
      projection F I (graph F I)^d*projection F I (primeWord F I p)^(f/Nat.card (image F I chi))∈H)
        hgen').mpr (Subgroup.mem_zpowers _)
  apply (image_mem_iff_compensated F I p hKL hn chi
    ((graph F I)^d*(primeWord F I p)^(f/Nat.card (image F I chi)))).mp
  simpa only [map_mul,map_pow] using hm

end Feit.StandardLinearNoGraphArithmeticR7
