import Feit.VirtualSelectedIrrR2
import Feit.VirtualMultiplicityCharacter

/-! The four original isolated triality constituents are selected from their
literal multiplicity-free sum. Distinctness of the displayed degrees is proved;
rationality and domain fixedness are consequences of the same total character.
No individual rationality, invariance, multiplicity or rational form is input. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.TrialityFourConstituentsR32

def exponent (i : Fin 4) : ℕ :=
  if i = 0 then 0 else if i = 1 then 3 else if i = 2 then 1 else 4

def degree (q : ℕ) (i : Fin 4) : ℕ :=
  q ^ exponent i * (q ^ 8 + q ^ 4 + 1)

theorem degree_injective (q : ℕ) (hq : 3 ≤ q) : Function.Injective (degree q) := by
  have he : Function.Injective exponent := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [exponent]
  intro i j hij
  apply he
  apply (pow_right_strictMono₀ (show 1 < q by omega)).injective
  exact mul_right_cancel₀ (by positivity : q ^ 8 + q ^ 4 + 1 ≠ 0) hij

variable {G : Type*} [Group G] [Finite G]

def literalSum (chi : Fin 4 → Irr G) : VirtualCharacter G :=
  ∑ i, Finsupp.single (chi i) 1

theorem literalSum_values (chi : Fin 4 → Irr G) (g : G) :
    VirtualCharacter.character (literalSum chi) g = ∑ i, chi i g := by
  change VirtualCharacter.characterAddHom (∑ i, Finsupp.single (chi i) 1) g = _
  rw [map_sum]
  simp [VirtualCharacter.characterAddHom]

theorem literalSum_at (chi : Fin 4 → Irr G) (hchi : Function.Injective chi) (i : Fin 4) :
    literalSum chi (chi i) = 1 := by
  simp [literalSum, Finsupp.finsetSum_apply, Finsupp.single_apply, hchi.eq_iff]

theorem literalSum_ne_zero (chi : Fin 4 → Irr G) (psi : Irr G)
    (hpsi : literalSum chi psi ≠ 0) : ∃ i, chi i = psi := by
  by_contra! hn
  apply hpsi
  simp [literalSum, Finsupp.finsetSum_apply, Finsupp.single_apply, hn]

theorem character_injective (q : ℕ) (hq : 3 ≤ q) (chi : Fin 4 → Irr G)
    (hdegree : ∀ i, (chi i).degree = degree q i) : Function.Injective chi := by
  intro i j hij
  apply degree_injective q hq
  rw [← hdegree i, ← hdegree j, hij]

theorem unique_degree (q : ℕ) (hq : 3 ≤ q) (chi : Fin 4 → Irr G)
    (hdegree : ∀ i, (chi i).degree = degree q i) (i : Fin 4) (psi : Irr G)
    (hpsi : literalSum chi psi ≠ 0) (hd : psi.degree = (chi i).degree) : psi = chi i := by
  obtain ⟨j, rfl⟩ := literalSum_ne_zero chi psi hpsi
  have hji : j = i := degree_injective q hq (by rw [← hdegree j, ← hdegree i]; exact hd)
  subst j
  rfl

theorem constituent_field (q : ℕ) (hq : 3 ≤ q) (chi : Fin 4 → Irr G)
    (hdegree : ∀ i, (chi i).degree = degree q i)
    (hG : BrauerRealisationInput G)
    (hrational : ∀ g, ∃ c : ℚ, (∑ i, chi i g) = (c : ℂ)) (i : Fin 4) :
    (chi i).field = ⊥ := by
  have hrat : VirtualCharacter.RationalValuesR2 (literalSum chi) := by
    intro g
    simpa only [literalSum_values] using hrational g
  apply VirtualCharacter.selected_field_eq_bot_of_rational_r2 hG (literalSum chi) hrat
    (fun c => c = 1) (fun d => d = (chi i).degree) (chi i)
  · exact ⟨literalSum_at chi (character_injective q hq chi hdegree) i, rfl⟩
  · intro psi hp
    exact unique_degree q hq chi hdegree i psi (by rw [hp.1]; decide) hp.2

theorem constituent_multiplicity (q : ℕ) (hq : 3 ≤ q) (chi : Fin 4 → Irr G)
    (hdegree : ∀ i, (chi i).degree = degree q i)
    (total : G → ℂ) (htotal : ∀ g, total g = ∑ i, chi i g) (i : Fin 4) :
    characterInnerProduct (chi i : G → ℂ) total = 1 := by
  have ht : total = VirtualCharacter.character (literalSum chi) := by
    funext g
    rw [literalSum_values, htotal]
  rw [ht, VirtualCharacter.coefficient_eq_pairing,
    literalSum_at chi (character_injective q hq chi hdegree) i]
  norm_num

theorem constituent_domain_fixed (q : ℕ) (hq : 3 ≤ q) (chi : Fin 4 → Irr G)
    (hdegree : ∀ i, (chi i).degree = degree q i) (e : MulAut G)
    (htotal : ∀ g, (∑ i, chi i (e g)) = ∑ i, chi i g) (i : Fin 4) (g : G) :
    chi i (e g) = chi i g := by
  let chi' : Fin 4 → Irr G := fun i => Irr.domainConjugate e (chi i)
  have hdeg' (j : Fin 4) : (chi' j).degree = degree q j := by
    simp only [chi', Irr.degree_domainConjugate_r2, hdegree]
  have hs : literalSum chi' = literalSum chi := by
    apply VirtualCharacter.character_injective
    funext x
    simp only [literalSum_values, chi', Irr.domainConjugate_apply]
    exact htotal x
  have hm : literalSum chi (chi' i) = 1 := by
    rw [← hs]
    exact literalSum_at chi' (character_injective q hq chi' hdeg') i
  have hi : chi' i = chi i := unique_degree q hq chi hdegree i (chi' i)
    (by rw [hm]; decide) (Irr.degree_domainConjugate_r2 e (chi i))
  have hv := congrArg (fun psi : Irr G => psi g) hi
  simpa only [chi', Irr.domainConjugate_apply] using hv

end Feit.TrialityFourConstituentsR32
