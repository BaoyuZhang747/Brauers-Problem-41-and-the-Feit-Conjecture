import Feit.StandardLinearNoGraphArithmeticR7
import Feit.GraphFieldPresentSubgroupR7

/-! Actual field image and literal prime-word arithmetic when the original
SL character stabilizer image contains pure graph. The field image is taken
through the proved actual quotient equivalence. Its positive canonical step,
its exact order, and both character-fixing GL compensations are derived. -/

noncomputable section
open scoped Classical
namespace Feit.StandardLinearGraphPresentArithmeticR7
open Matrix StandardLinearAutomorphismsR3 StandardLinearOuterFactorsR7
open StandardLinearStabilizerImageR7 StandardLinearGraphFieldOuterR7
open StandardLinearNoGraphArithmeticR7

variable (F I : Type) [Field F] [Finite F] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (SpecialLinearGroup I F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F I)]

def coordinates (hn : 3≤Fintype.card I) (chi : Irr (SpecialLinearGroup I F)) :
    Subgroup (Multiplicative (ZMod 2) × (F ≃ₐ[ZMod p] F)) :=
  (image F I chi).comap (outerEquiv F I p hKL hn).toMonoidHom

def fieldImage (hn : 3≤Fintype.card I) (chi : Irr (SpecialLinearGroup I F)) :
    Subgroup (F ≃ₐ[ZMod p] F) :=
  (coordinates F I p hKL hn chi).map (MonoidHom.snd (Multiplicative (ZMod 2)) (F ≃ₐ[ZMod p] F))

include hKL in
theorem pureGraph_arithmetic (hn : 3≤Fintype.card I) (f : ℕ) (hq : Nat.card F=p^f)
    (chi : Irr (SpecialLinearGroup I F))
    (hgraph : projection F I (graph F I)∈image F I chi) :
    let r₀ := Nat.card (fieldImage F I p hKL hn chi)
    let k := f/r₀
    Nat.card (image F I chi)=2*r₀ ∧ r₀∣f ∧ 0<k ∧ k*r₀=f ∧
      image F I chi=Subgroup.zpowers (projection F I (graph F I)) ⊔
        Subgroup.zpowers (projection F I (primeWord F I p)^k) ∧
      ((primeWord F I p)^k)^r₀=1 ∧
      (∃g : GeneralLinearGroup I F,
        Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*(primeWord F I p)^k) chi=chi) ∧
      (∃z : GeneralLinearGroup I F,
        Irr.automorphism (LinearMatrixConjugationR3.specialLinear z*graph F I) chi=chi) := by
  letI : CommGroup (F ≃ₐ[ZMod p] F) := IsCyclic.commGroup
  let e := outerEquiv F I p hKL hn
  let H := coordinates F I p hKL hn chi
  let phi := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F
  have hc : Nat.card (F ≃ₐ[ZMod p] F)=f :=
    (IsGalois.card_aut_eq_finrank (ZMod p) F).trans (prime_degree F p f hq)
  have hphi : orderOf phi=Nat.card (F ≃ₐ[ZMod p] F) :=
    (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (ZMod p) F).trans
      (IsGalois.card_aut_eq_finrank (ZMod p) F).symm
  have hgmap : e (Multiplicative.ofAdd (1:ZMod 2),1)=projection F I (graph F I) :=
    outerHom_graph F I p
  have hH : (Multiplicative.ofAdd (1:ZMod 2),(1:F ≃ₐ[ZMod p] F))∈H := by
    change e (Multiplicative.ofAdd (1:ZMod 2),1)∈image F I chi
    rw [hgmap]
    exact hgraph
  have hmap : H.map e.toMonoidHom=image F I chi :=
    Subgroup.map_comap_eq_self_of_surjective e.surjective _
  have hcardH : Nat.card H=Nat.card (image F I chi) :=
    (Nat.card_congr (e.subgroupMap H).toEquiv).trans
      (congrArg (fun S : Subgroup (Outer F I) => Nat.card S) hmap)
  have hcard := GraphFieldPresentSubgroupR7.card_eq (F ≃ₐ[ZMod p] F) H hH
  have hs := GraphFieldPresentSubgroupR7.step_relations (F ≃ₐ[ZMod p] F) H hH
  have hgen := GraphFieldPresentSubgroupR7.generators (F ≃ₐ[ZMod p] F) H hH phi hphi
  rw [hc] at hs hgen
  rw [hcardH] at hcard
  change Nat.card (fieldImage F I p hKL hn chi)∣f ∧
    0<f/Nat.card (fieldImage F I p hKL hn chi) ∧
    (f/Nat.card (fieldImage F I p hKL hn chi))*Nat.card (fieldImage F I p hKL hn chi)=f at hs
  have hprime : e ((1:Multiplicative (ZMod 2)),phi)=projection F I (primeWord F I p) :=
    outerHom_field F I p phi
  have hpmap (k : ℕ) : e ((1:Multiplicative (ZMod 2)),phi^k)=projection F I (primeWord F I p)^k := by
    calc
      e ((1:Multiplicative (ZMod 2)),phi^k)=e (((1:Multiplicative (ZMod 2)),phi)^k) := by
        congr 1
        apply Prod.ext
        · exact (one_pow k).symm
        · rfl
      _=(e ((1:Multiplicative (ZMod 2)),phi))^k := map_pow e _ _
      _=projection F I (primeWord F I p)^k := by rw [hprime]
  have hgen' := congrArg (fun S : Subgroup (Multiplicative (ZMod 2) × (F ≃ₐ[ZMod p] F)) => S.map e.toMonoidHom) hgen
  rw [hmap,Subgroup.map_sup,MonoidHom.map_zpowers,MonoidHom.map_zpowers] at hgen'
  change image F I chi=Subgroup.zpowers (e (Multiplicative.ofAdd (1:ZMod 2),1)) ⊔
    Subgroup.zpowers (e (1,phi^(f/Nat.card (fieldImage F I p hKL hn chi)))) at hgen'
  rw [hgmap,hpmap] at hgen'
  have hpf : (primeWord F I p)^f=1 := by
    rw [primeWord_pow]
    have hpow : phi^f=1 := by
      rw [←hc,←hphi]
      exact pow_orderOf_eq_one _
    change LinearCoefficientAutomorphismsR3.specialLinear (phi^f).toRingEquiv=1
    rw [hpow]
    exact coefficients_refl F I
  refine ⟨hcard,hs.1,hs.2.1,hs.2.2,hgen',?_,?_,?_⟩
  · rw [←pow_mul,hs.2.2]
    exact hpf
  · apply (image_mem_iff_compensated F I p hKL hn chi
      ((primeWord F I p)^(f/Nat.card (fieldImage F I p hKL hn chi)))).mp
    rw [map_pow]
    exact (congrArg (fun S : Subgroup (Outer F I) =>
      projection F I (primeWord F I p)^(f/Nat.card (fieldImage F I p hKL hn chi))∈S)
      hgen').mpr (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
  · exact (pure_graph_mem_iff F I p hKL hn chi).mp hgraph

end Feit.StandardLinearGraphPresentArithmeticR7
