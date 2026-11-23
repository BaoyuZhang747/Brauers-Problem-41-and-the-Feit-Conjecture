import Feit.FiniteCyclicFixedFields
import Feit.ComponentSourceCondition

/-! The actual inner-action construction in finite_cyclic.tex 46--53.
The ambient group is the original group, H=Z(G)<x>, and the upper
representation is the original R. The central character, exact field,
scalar agreement and the transported inner action are all literal. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.FiniteCyclicInnerAction
open FiniteCyclicCarrier

variable {G : Type*} [Group G] [Finite G] (ρ : OrdinaryIrreducibleCharacter G)

def normalCharacter : OrdinaryIrreducibleCharacter (⊤ : Subgroup G) :=
  ρ.pullbackOfEquiv Subgroup.topEquiv

def extension : CharacterExtensions (⊤ : Subgroup G) (Irr.ofOrdinary (normalCharacter ρ)) :=
  ⟨Irr.ofOrdinary ρ, fun _ => rfl⟩

omit [Finite G] in
theorem central_invariant (x : G) (z : Subgroup.center G) :
    ρ.centralCharacter (conjugationAction (Subgroup.center G) x z) = ρ.centralCharacter z := by
  apply Units.ext
  rw [ρ.centralCharacter_coe_eq_character_div_degree,
    ρ.centralCharacter_coe_eq_character_div_degree]
  exact congrArg (fun t : ℂ => t / (ρ.degree : ℂ)) (ρ.character_conj (z : G) x)

variable (x : G) (c : ℂˣ)
  (hpower : ∀ j : ℕ, ∀ hj : x ^ j ∈ Subgroup.center G,
    c ^ j = ρ.centralCharacter ⟨x ^ j, hj⟩)

def line : carrier (Subgroup.center G) x →* ℂˣ :=
  FiniteCyclicCarrier.line (Subgroup.center G) x ρ.centralCharacter c
    (central_invariant ρ x) hpower

theorem line_value (z : Subgroup.center G) (j : ℤ) :
    line ρ x c hpower
      (Subgroup.inclusion (le_carrier (Subgroup.center G) x) z * generator (Subgroup.center G) x ^ j) =
      ρ.centralCharacter z * c ^ j :=
  line_zpow (Subgroup.center G) x ρ.centralCharacter c (central_invariant ρ x) hpower z j

theorem line_field : characterField (fun g => (line ρ x c hpower g : ℂ)) =
    valueField (Subgroup.center G) ρ.centralCharacter c :=
  FiniteCyclicCarrier.line_field (Subgroup.center G) x ρ.centralCharacter c
    (central_invariant ρ x) hpower

theorem lower_normal_field :
    (alpha (⊤ : Subgroup G) (Subgroup.center G) x (line ρ x c hpower)).field =
      valueField (Subgroup.center G) ρ.centralCharacter c := by
  unfold line
  rw [alpha_line_field (⊤ : Subgroup G) (Subgroup.center G) x le_top
    ρ.centralCharacter c (central_invariant ρ x) hpower]
  have he : QuotientGroup.mk' (⊤ : Subgroup G) x = 1 :=
    (QuotientGroup.eq_one_iff x).mpr (Subgroup.mem_top x)
  rw [he, orderOf_one, pow_one]

def centralizerEquiv : Subgroup.centralizer ((⊤ : Subgroup G) : Set G) ≃* Subgroup.center G :=
  MulEquiv.subgroupCongr (Subgroup.centralizer_univ)

omit [Finite G] in
theorem scalar_line (z : Subgroup.centralizer ((⊤ : Subgroup G) : Set G)) :
    FiniteCyclicCentralCharacter.line (⊤ : Subgroup G) le_top (normalCharacter ρ) z =
      ρ.centralCharacter (centralizerEquiv z) := by
  apply Units.ext
  rw [FiniteCyclicCentralCharacter.line_coe,
    ρ.centralCharacter_coe_eq_character_div_degree]
  rfl

def scalarCharacter : Subgroup.centralizer ((⊤ : Subgroup G) : Set G) →* cyclotomicClosureˣ :=
  (LinearCharacterGalois.closure ρ.centralCharacter).comp centralizerEquiv.toMonoidHom

variable {r : ℕ} (R : Representation cyclotomicClosure G (Fin r → cyclotomicClosure))
  (hR : ∀ g : G, (R.character g : ℂ) = ρ.character g)

include hR in
theorem upper_scalar (z : Subgroup.centralizer ((⊤ : Subgroup G) : Set G))
    (v : Fin r → cyclotomicClosure) : R (z : G) v = (scalarCharacter ρ z : cyclotomicClosure) • v := by
  have ht (t : (⊤ : Subgroup G)) : (R.character (t : G) : ℂ) =
      (normalCharacter ρ).character t := hR t
  have he := FiniteCyclicCentralCharacter.scalar (⊤ : Subgroup G) le_top
    (normalCharacter ρ) R ht z v
  have hl : LinearCharacterGalois.closure
      (FiniteCyclicCentralCharacter.line (⊤ : Subgroup G) le_top (normalCharacter ρ)) z =
        scalarCharacter ρ z := by
    apply Units.ext
    apply Subtype.ext
    change _ = ((LinearCharacterGalois.closure ρ.centralCharacter
      (centralizerEquiv z) : cyclotomicClosure) : ℂ)
    rw [LinearCharacterGalois.closure_coe, LinearCharacterGalois.closure_coe, scalar_line]
  rw [hl] at he
  exact he

variable (hproper : carrier (Subgroup.center G) x < ⊤)
  (hfield : ρ.field ≤ valueField (Subgroup.center G) ρ.centralCharacter c)

include hproper in
omit [Finite G] in
theorem geometry : MatchedPairGeometry (⊤ : Subgroup G) (carrier (Subgroup.center G) x) where
  normal := inferInstance
  centralizer_le := by
    rw [show Subgroup.centralizer ((⊤ : Subgroup G) : Set G) = Subgroup.center G
      from Subgroup.centralizer_univ]
    exact le_carrier (Subgroup.center G) x
  factor g := ⟨⟨g, Subgroup.mem_top g⟩, 1, by simp⟩
  lower_proper := by simpa only [top_inf_eq] using hproper

def matchedPair : CyclotomicMatchedPairData (⊤ : Subgroup G) (carrier (Subgroup.center G) x)
    (normalCharacter ρ) (conjugationImage (⊤ : Subgroup G)) :=
  cyclotomicMatchedPairOfRepresentations (⊤ : Subgroup G) (carrier (Subgroup.center G) x)
    (normalCharacter ρ) (alpha (⊤ : Subgroup G) (Subgroup.center G) x (line ρ x c hpower))
    (geometry x hproper) R (CyclotomicLinearCharacter.representation (line ρ x c hpower))
    (fun t => hR t) (lower_affords (⊤ : Subgroup G) (Subgroup.center G) x (line ρ x c hpower))
    (scalarCharacter ρ) (upper_scalar ρ R hR)
    (fun z v => lower_scalar (Subgroup.center G) x ρ.centralCharacter c
      (central_invariant ρ x) hpower (centralizerEquiv z) v)
    (by
      intro σ hσ
      rw [lower_normal_field ρ x c hpower] at hσ
      have hY : characterField (fun g => (line ρ x c hpower g : ℂ)) ≤
          valueField (Subgroup.center G) ρ.centralCharacter c :=
        (line_field ρ x c hpower).le
      obtain ⟨Q, _⟩ := CyclotomicFixedReturns.commonReturn (⊤ : Subgroup G)
        (Irr.ofOrdinary (normalCharacter ρ)) (extension ρ) R hR
        (carrier (Subgroup.center G) x) (line ρ x c hpower)
        (valueField (Subgroup.center G) ρ.centralCharacter c) hfield hY σ hσ
      exact ⟨Q⟩)

omit [Finite G] in
theorem inner_image : (conjugationImage (⊤ : Subgroup G)).map
    (MulAut.congr (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G)).toMonoidHom =
      innerAutomorphisms G := by
  change (conjugationAction (⊤ : Subgroup G)).range.map _ = (MulAut.conj : G →* MulAut G).range
  rw [← MonoidHom.range_comp]
  congr 1
  ext g t
  rfl

/-- The source witness has exactly the original ambient group and character,
and its transported action is the actual group of inner automorphisms. -/
def realization : CyclotomicMatchedPairRealization G ρ (innerAutomorphisms G) where
  ambient := G
  normal := ⊤
  lower := carrier (Subgroup.center G) x
  normalEquiv := Subgroup.topEquiv
  actionGroup := conjugationImage (⊤ : Subgroup G)
  pair := matchedPair ρ x c hpower R hR hproper hfield
  action_image := inner_image

@[simp] theorem realization_upper :
    (realization ρ x c hpower R hR hproper hfield).pair.upper = R := rfl

@[simp] theorem realization_lower :
    (realization ρ x c hpower R hR hproper hfield).pair.lower =
      CyclotomicLinearCharacter.representation (line ρ x c hpower) := rfl

@[simp] theorem realization_alpha_field :
    (realization ρ x c hpower R hR hproper hfield).pair.alpha.field =
      valueField (Subgroup.center G) ρ.centralCharacter c :=
  lower_normal_field ρ x c hpower

@[simp] theorem realization_action :
    (realization ρ x c hpower R hR hproper hfield).action = (MulAut.conj : G →* MulAut G) := by
  ext g t
  rfl

end Feit.FiniteCyclicInnerAction
