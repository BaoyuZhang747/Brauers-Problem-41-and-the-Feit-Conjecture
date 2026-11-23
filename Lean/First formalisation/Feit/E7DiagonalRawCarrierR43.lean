import Feit.E7DiagonalProductCarrierR43

/-! Original diagonal-field intersection, properness and lower field.
From actual normalized carrier relations, the line on its intersection with
S is constructed and its exact field is derived from the retained L-line.
The original torus/Lang relations are still explicit. No matched pair or
lower-extension conclusion is an input. -/

noncomputable section
open scoped IsMulCommutative
namespace Feit.E7DiagonalRawCarrierR43
open CyclicNormCarrier E7DiagonalSamePairR43

variable {A : Type} [Group A] [Finite A]

def of_normalized_relations
    (S D B L : Subgroup A) [D.Normal] [IsMulCommutative B]
    (hSD : S ≤ D) (hBD : B ≤ D) (hLS : L ≤ S) (hLB : L ≤ B)
    (hnonabelian : ¬ IsMulCommutative S)
    (hSB : S ⊔ B = D) (phi h : A)
    (hcoset : QuotientGroup.mk' D h = QuotientGroup.mk' D phi)
    (hgenerate : D ⊔ Subgroup.zpowers h = ⊤)
    (hnormalizes : h ∈ Subgroup.normalizer (B : Set A))
    (hpower : h ^ period D h ∈ B)
    (beta : B →* ℂˣ) (kappa : L →* ℂˣ)
    (hbetaL : ∀ l : L, beta (Subgroup.inclusion hLB l) = kappa l)
    (hbetaInv : ∀ b : B, ∀ hb : h * (b : A) * h⁻¹ ∈ B,
      beta ⟨h * (b : A) * h⁻¹, hb⟩ = beta b)
    (K : IntermediateField ℚ ℂ)
    (hbetaField : characterField (fun b => (beta b : ℂ)) ≤ K)
    (hkappaField : characterField (fun l => (kappa l : ℂ)) = K)
    (t : cyclotomicClosureˣ)
    (hpowerValue : (Units.map cyclotomicClosure.subtype.toMonoidHom t) ^ period D h =
      beta ⟨h ^ period D h, hpower⟩) : RawCarrier S D phi K t := by
  have hinter :=
    (E7DiagonalNormalizedCarrierLineR38.exists_line D B h hBD hnormalizes hpower
      beta (Units.map cyclotomicClosure.subtype.toMonoidHom t) hbetaInv hpowerValue).1
  have hMB : S ⊓ carrier B h ≤ B := by
    intro x hx
    rw [← hinter]
    exact ⟨hx.2, hSD hx.1⟩
  have hLM : L ≤ S ⊓ carrier B h :=
    le_inf hLS (hLB.trans (le_carrier B h))
  let alphaLine := beta.comp (Subgroup.inclusion hMB)
  let alpha := OrdinaryIrreducibleCharacter.ofLinearCharacter alphaLine
  have htrace (x : (S ⊓ carrier B h : Subgroup A)) :
      alpha.character x = (beta ⟨x.val, hMB x.property⟩ : ℂ) := by
    exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character alphaLine x
  have hfield : alpha.field = K := by
    apply le_antisymm
    · apply characterField_le_iff.mpr
      intro x
      rw [htrace]
      exact hbetaField (mem_characterField _ _)
    · rw [← hkappaField]
      have he : (fun l : L => alpha.character (Subgroup.inclusion hLM l)) =
          (fun l : L => (kappa l : ℂ)) := by
        funext l
        rw [htrace]
        exact congrArg Units.val (hbetaL l)
      have hle := characterField_comp_le alpha.character (Subgroup.inclusion hLM)
      change characterField (fun l : L => alpha.character (Subgroup.inclusion hLM l)) ≤ _ at hle
      rwa [he] at hle
  have hproper : S ⊓ carrier B h < S := by
    apply lt_of_le_of_ne inf_le_left
    intro he
    apply hnonabelian
    apply IsMulCommutative.of_comm
    intro x y
    have hx : (x : A) ∈ B := hMB (by rw [he]; exact x.property)
    have hy : (y : A) ∈ B := hMB (by rw [he]; exact y.property)
    apply Subtype.ext
    exact congrArg (fun b : B => (b : A))
      (mul_comm (⟨x.val, hx⟩ : B) (⟨y.val, hy⟩ : B))
  have hcover : S ⊔ carrier B h = ⊤ := by
    change S ⊔ (B ⊔ Subgroup.zpowers h) = ⊤
    rw [← sup_assoc, hSB, hgenerate]
  exact {
    base := B
    generator := h
    base_le := hBD
    normalizes := hnormalizes
    power_mem := hpower
    beta := beta
    beta_invariant := hbetaInv
    power_value := hpowerValue
    generator_coset := hcoset
    beta_field := hbetaField
    intersection_le := hMB
    alpha := alpha
    alpha_trace := htrace
    alpha_field := hfield
    covers := hcover
    proper := hproper }

end Feit.E7DiagonalRawCarrierR43
