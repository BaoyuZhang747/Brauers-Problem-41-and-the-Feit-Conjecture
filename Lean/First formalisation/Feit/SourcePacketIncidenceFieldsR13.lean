import Feit.SourcePacketIncidencePermutationR13
import Feit.OrdinaryNormalPacketFieldR6
import Feit.OrdinaryCyclotomicPacketsR6
import Feit.OrdinarySurjectiveInflationR6
import Feit.FiniteInductionPairingR3

/-! The individual character fields for the same constructed source permutation.
The only additional condition is the manuscript's equivalence of the two
packet-set coefficient stabilizers. No cyclic quotient or field equality is supplied. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.SourcePacketIncidenceFieldsR13
open OrdinarySurjectiveInflationR6 OrdinaryInductionPacketTotalR6
open ParabolicLeviProjectionR13 ParabolicLeviIntersectionR13
open SourcePacketIncidencePermutationR13 ExtensionReturnFieldDegree

private theorem image_range_eq_of_fixed {I X : Type*} (f : X → X) (v : I → X)
    (h : ∀ i, f (v i) = v i) : f '' Set.range v = Set.range v := by
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (h i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨v i, ⟨i, rfl⟩, h i⟩

private theorem inflated_pairing_galois {A D : Type} [Group A] [Finite A]
    [Group D] [Finite D] (H : Subgroup A) (f : H →* D) (hf : Function.Surjective f)
    (hA : BrauerRealisationInput A) (hD : BrauerRealisationInput D)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (chi : Irr A) (beta : Irr D) :
    characterInnerProduct (Irr.galoisConjugate hA sigma chi : A → ℂ)
      (inducedCharacterFunction H (fun p => Irr.galoisConjugate hD sigma beta (f p))) =
      characterInnerProduct (chi : A → ℂ)
        (inducedCharacterFunction H (fun p => beta (f p))) := by
  letI : Fintype A := Fintype.ofFinite A
  have hb : ∀ p : H, OrdinarySurjectiveInflationR6.inflate f hf (Irr.galoisConjugate hD sigma beta) p =
      (sigma ((OrdinarySurjectiveInflationR6.inflate f hf beta).closureValue p) : ℂ) := by
    intro p
    have he : (OrdinarySurjectiveInflationR6.inflate f hf beta).closureValue p = beta.closureValue (f p) := by
      apply Subtype.ext
      simp only [Irr.closureValue_coe, OrdinarySurjectiveInflationR6.inflate_apply]
    rw [OrdinarySurjectiveInflationR6.inflate_apply, Irr.galoisConjugate_apply, he]
  have hc := OrdinaryCyclotomicPacketsR6.pairing_eq_of_values H.subtype sigma
    (OrdinarySurjectiveInflationR6.inflate f hf beta) (OrdinarySurjectiveInflationR6.inflate f hf (Irr.galoisConjugate hD sigma beta))
    chi (Irr.galoisConjugate hA sigma chi) hb (Irr.galoisConjugate_apply hA sigma chi)
  have hr (a : Irr A) (b : Irr D) :
      characterInnerProduct (a : A → ℂ)
        (inducedCharacterFunction H (fun p => b (f p))) =
      characterInnerProduct (OrdinarySurjectiveInflationR6.inflate f hf b : H → ℂ) ((a : A → ℂ) ∘ H.subtype) := by
    calc
      _ = characterInnerProduct (inducedCharacterFunction H (fun p => b (f p))) a :=
        characterInnerProduct_comm _ _
      _ = characterInnerProduct (inducedCharacterFunction H
          (OrdinarySurjectiveInflationR6.inflate f hf b : H → ℂ)) a :=
        congrArg (fun v : H → ℂ => characterInnerProduct (inducedCharacterFunction H v) a)
          (funext (OrdinarySurjectiveInflationR6.inflate_apply f hf b)).symm
      _ = _ := FiniteInductionPairingR3.induced_irr_irr H
        (OrdinarySurjectiveInflationR6.inflate f hf b) a
  exact (hr _ _).trans (hc.trans (hr _ _).symm)

variable {G : Type} [Group G] [Fintype G]
  (P L U N : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal] (hUN : U ≤ N)

variable [N.Normal] [IsMulCommutative (G ⧸ N)]
  [Fintype (Irr (G ⧸ N))] [Fintype (G ⧸ N →* ℂˣ)]
  (r : ℕ) (rho : Irr G) (psi : Irr L)
  (chi : Fin r → Irr N) (beta : Fin r → Irr (N.subgroupOf L))
  (hchi : Function.Injective chi) (hbeta : Function.Injective beta)
  (hrho : ∀ n : N, rho n.val = ∑ i, chi i n)
  (hpsi : ∀ l : N.subgroupOf L, psi l.val = ∑ j, beta j l)
  (cover : ∀ g : G, ∃ n : N, ∃ l : L, g = (n : G) * (l : G))
  (htotal : (∑ tau : Irr (G ⧸ N), characterInnerProduct
    (fun g => tau (QuotientGroup.mk' N g) * rho g)
    (inducedCharacterFunction P
      (fun p => psi (projection P L U hLP hUP hdis hfactor p)))) = (r : ℂ))

variable (hN : BrauerRealisationInput N) (hD : BrauerRealisationInput (N.subgroupOf L))
  (hsets : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
    Irr.galoisConjugate hN sigma '' Set.range chi = Set.range chi ↔
      Irr.galoisConjugate hD sigma '' Set.range beta = Set.range beta)

include hsets in
theorem fixed_iff (i : Fin r) (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    Irr.galoisConjugate hN sigma (chi i) = chi i ↔
      Irr.galoisConjugate hD sigma
        (beta (permutation P L U N hLP hUP hdis hfactor hUN r rho psi chi beta
          hchi hbeta hrho hpsi cover htotal i)) =
        beta (permutation P L U N hLP hUP hdis hfactor hUN r rho psi chi beta
          hchi hbeta hrho hpsi cover htotal i) := by
  let pi := permutation P L U N hLP hUP hdis hfactor hUN r rho psi chi beta
    hchi hbeta hrho hpsi cover htotal
  change Irr.galoisConjugate hN sigma (chi i) = chi i ↔
    Irr.galoisConjugate hD sigma (beta (pi i)) = beta (pi i)
  let f : P.subgroupOf N →* N.subgroupOf L :=
    (lowerProjection P L U hLP hUP hdis hfactor N hUN).comp
      (intersectionEquiv P N).toMonoidHom
  have hf : Function.Surjective f :=
    (lowerProjection_surjective P L U hLP hUP hdis hfactor N hUN).comp
      (intersectionEquiv P N).surjective
  have hp (a b : Fin r) : characterInnerProduct (chi a : N → ℂ)
      (inducedCharacterFunction (P.subgroupOf N) (fun p => beta b (f p))) =
      if pi a = b then 1 else 0 :=
    pairing_eq_indicator P L U N hLP hUP hdis hfactor hUN r rho psi chi beta
      hchi hbeta hrho hpsi cover htotal a b
  have hc := inflated_pairing_galois (P.subgroupOf N) f hf hN hD sigma (chi i) (beta (pi i))
  have hchi_mem (a : Fin r) : Irr.LiesAbove N.subtype (chi a) rho :=
    (OrdinaryRestrictionPacketEnumerationR12.liesAbove_iff N rho chi hchi hrho (chi a)).mpr ⟨a, rfl⟩
  have hbeta_mem (b : Fin r) : Irr.LiesAbove (N.subgroupOf L).subtype (beta b) psi :=
    (OrdinaryRestrictionPacketEnumerationR12.liesAbove_iff
      (N.subgroupOf L) psi beta hbeta hpsi (beta b)).mpr ⟨b, rfl⟩
  constructor
  · intro hfix
    have hall (a : Fin r) : Irr.galoisConjugate hN sigma (chi a) = chi a :=
      OrdinaryNormalPacketFieldR6.coefficient_fixes_constituents N hN rho (chi i)
        (hchi_mem i) sigma hfix (chi a) (hchi_mem a)
    have hs := (hsets sigma).mp (image_range_eq_of_fixed _ chi hall)
    have hm : Irr.galoisConjugate hD sigma (beta (pi i)) ∈
        Irr.galoisConjugate hD sigma '' Set.range beta := ⟨beta (pi i), ⟨pi i, rfl⟩, rfl⟩
    rw [hs] at hm
    obtain ⟨j, hj⟩ := hm
    rw [hfix, ← hj] at hc
    rw [hp i j, hp i (pi i), if_pos rfl] at hc
    have he : pi i = j := by
      by_contra hn
      rw [if_neg hn] at hc
      exact zero_ne_one hc
    rw [← he] at hj
    exact hj.symm
  · intro hfix
    have hall (b : Fin r) : Irr.galoisConjugate hD sigma (beta b) = beta b :=
      OrdinaryNormalPacketFieldR6.coefficient_fixes_constituents (N.subgroupOf L) hD psi
        (beta (pi i)) (hbeta_mem (pi i)) sigma hfix (beta b) (hbeta_mem b)
    have hs := (hsets sigma).mpr (image_range_eq_of_fixed _ beta hall)
    have hm : Irr.galoisConjugate hN sigma (chi i) ∈
        Irr.galoisConjugate hN sigma '' Set.range chi := ⟨chi i, ⟨i, rfl⟩, rfl⟩
    rw [hs] at hm
    obtain ⟨k, hk⟩ := hm
    rw [hfix, ← hk] at hc
    rw [hp k (pi i), hp i (pi i), if_pos rfl] at hc
    have he : pi k = pi i := by
      by_contra hn
      rw [if_neg hn] at hc
      exact zero_ne_one hc
    have hki : k = i := pi.injective he
    rw [hki] at hk
    exact hk.symm

include hN hD hsets in
theorem field_eq (i : Fin r) :
    (chi i).field =
      (beta (permutation P L U N hLP hUP hdis hfactor hUN r rho psi chi beta
        hchi hbeta hrho hpsi cover htotal i)).field := by
  have hs : (characterFieldInClosure (chi i)).fixingSubgroup =
      (characterFieldInClosure (beta (permutation P L U N hLP hUP hdis hfactor hUN
        r rho psi chi beta hchi hbeta hrho hpsi cover htotal i))).fixingSubgroup := by
    ext sigma
    rw [mem_characterFieldInClosure_fixing, mem_characterFieldInClosure_fixing,
      ← Irr.galoisConjugate_eq_self_iff hN, ← Irr.galoisConjugate_eq_self_iff hD]
    exact fixed_iff P L U N hLP hUP hdis hfactor hUN r rho psi chi beta
      hchi hbeta hrho hpsi cover htotal hN hD hsets i sigma
  have hf := congrArg (IntermediateField.fixedField (F := ℚ) (E := cyclotomicClosure)) hs
  simp only [InfiniteGalois.fixedField_fixingSubgroup] at hf
  have he := congrArg IntermediateField.lift hf
  simpa only [characterFieldInClosure_lift] using he

end Feit.SourcePacketIncidenceFieldsR13
