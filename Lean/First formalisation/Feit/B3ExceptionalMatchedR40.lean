import Feit.FiniteCyclicFixedFields

/-! The exceptional B3 line on the SAME H supplies the lower representation.
The actual central decomposition and its two character values give scalar
agreement. Public fixed-field returns and the retained constructor then keep
the prescribed upper coefficient representation unchanged. -/

noncomputable section
namespace Feit.B3ExceptionalMatchedR40

/-- Join the constructed exceptional line to the prescribed upper extension.
The centre values are the original character facts, not a scalar-action or
common-return assumption. -/
theorem same_exceptional_matched
    {E : Type*} [Group E] [Finite E]
    (T H M Z3 : Subgroup E) [T.Normal]
    (hZT : Subgroup.centralizer (T : Set E) ≤ T)
    (rho : OrdinaryIrreducibleCharacter T)
    (X : CharacterExtensions T (Irr.ofOrdinary rho))
    {r : ℕ} (R : Representation cyclotomicClosure E (Fin r → cyclotomicClosure))
    (hR : ∀ g : E, (R.character g : ℂ) = X g)
    (hMH : M ≤ H) (hinter : T ⊓ H = M)
    (hproper : M < T) (hcover : T ⊔ H = ⊤)
    (beta : M →* ℂˣ) (Y : H →* ℂˣ)
    (hY : ∀ m : M, Y (Subgroup.inclusion hMH m) = beta m)
    (K : IntermediateField ℚ ℂ)
    (hbetaField : characterField (fun m => (beta m : ℂ)) = K)
    (hYField : characterField (fun h => (Y h : ℂ)) ≤ K)
    (hXField : X.val.field ≤ K)
    (z2 : E) (hZC : Z3 ≤ Subgroup.centralizer (T : Set E))
    (hzC : z2 ∈ Subgroup.centralizer (T : Set E))
    (hZM : Z3 ≤ M) (hzM : z2 ∈ M)
    (hdecomp : ∀ c : Subgroup.centralizer (T : Set E),
      ∃ a : Z3, ∃ n : ℕ, (c : E) = (a : E) * z2 ^ n)
    (hnu3 : ∀ a : Z3,
      FiniteCyclicCentralCharacter.line T hZT rho ⟨a, hZC a.property⟩ = 1)
    (hnu2 : (FiniteCyclicCentralCharacter.line T hZT rho ⟨z2, hzC⟩ : ℂ) = -1)
    (hbeta3 : ∀ a : Z3, beta ⟨a, hZM a.property⟩ = 1)
    (hbeta2 : (beta ⟨z2, hzM⟩ : ℂ) = -1) :
    ∃ P : CyclotomicMatchedPairData T H rho (conjugationImage T),
      P.alpha = OrdinaryIrreducibleCharacter.ofLinearCharacter
        (beta.comp (MulEquiv.subgroupCongr hinter).toMonoidHom) ∧
      P.alpha.field = K ∧ P.upperDimension = r ∧ HEq P.upper R ∧
      P.lowerDimension = 1 ∧ HEq P.lower (CyclotomicLinearCharacter.representation Y) := by
  let nu := FiniteCyclicCentralCharacter.line T hZT rho
  have hCM : Subgroup.centralizer (T : Set E) ≤ M := by
    intro c hc
    obtain ⟨a, n, he⟩ := hdecomp ⟨c, hc⟩
    change c = (a : E) * z2 ^ n at he
    rw [he]
    exact M.mul_mem (hZM a.property) (M.pow_mem hzM n)
  have hcentral (c : Subgroup.centralizer (T : Set E)) :
      nu c = beta ⟨c, hCM c.property⟩ := by
    obtain ⟨a, n, he⟩ := hdecomp c
    have heC : c = (⟨a, hZC a.property⟩ : Subgroup.centralizer (T : Set E)) *
        (⟨z2, hzC⟩ : Subgroup.centralizer (T : Set E)) ^ n := Subtype.ext he
    have heM : (⟨c, hCM c.property⟩ : M) =
        (⟨a, hZM a.property⟩ : M) * (⟨z2, hzM⟩ : M) ^ n := Subtype.ext he
    calc
      nu c = nu ((⟨a, hZC a.property⟩ : Subgroup.centralizer (T : Set E)) *
          (⟨z2, hzC⟩ : Subgroup.centralizer (T : Set E)) ^ n) := congrArg nu heC
      _ = beta ((⟨a, hZM a.property⟩ : M) * (⟨z2, hzM⟩ : M) ^ n) := by
        rw [map_mul, map_mul, map_pow, map_pow, hnu3 a, hbeta3 a]
        apply Units.ext
        simp only [one_mul, Units.val_pow_eq_pow_val]
        exact congrArg (fun z : ℂ => z ^ n) (hnu2.trans hbeta2.symm)
      _ = beta ⟨c, hCM c.property⟩ := congrArg beta heM.symm
  let geo : MatchedPairGeometry T H := {
    normal := inferInstance
    centralizer_le := hCM.trans hMH
    factor := by
      intro g
      have hg : g ∈ T ⊔ H := by rw [hcover]; trivial
      obtain ⟨t, ht, h, hh, he⟩ := Subgroup.mem_sup_of_normal_left.mp hg
      exact ⟨⟨t, ht⟩, ⟨h, hh⟩, he.symm⟩
    lower_proper := by rw [hinter]; exact hproper }
  let e : (T ⊓ H : Subgroup E) ≃* M := MulEquiv.subgroupCongr hinter
  let alpha := OrdinaryIrreducibleCharacter.ofLinearCharacter
    (beta.comp e.toMonoidHom)
  have halpha : alpha.field = K := by
    change characterField alpha.character = K
    have he : alpha.character = (fun m => (beta m : ℂ)) ∘ e := by
      funext m
      exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ m
    rw [he, characterField_comp_eq_of_surjective _ _ e.surjective, hbetaField]
  have hafford (m : (T ⊓ H : Subgroup E)) :
      ((CyclotomicLinearCharacter.representation Y).character
        ⟨m, m.property.2⟩ : ℂ) = alpha.character m := by
    rw [CyclotomicLinearCharacter.character_coe]
    have he := hY (e m)
    change Y ⟨m, m.property.2⟩ = beta (e m) at he
    exact (congrArg (fun z : ℂˣ => (z : ℂ)) he).trans
      (OrdinaryIrreducibleCharacter.ofLinearCharacter_character (beta.comp e.toMonoidHom) m).symm
  have hnormal (t : T) : (R.character (t : E) : ℂ) = rho.character t :=
    (hR (t : E)).trans (X.property t)
  let mu := LinearCharacterGalois.closure nu
  have hscalar (c : Subgroup.centralizer (T : Set E))
      (v : Fin 1 → cyclotomicClosure) :
      CyclotomicLinearCharacter.representation Y
        ⟨c, geo.centralizer_le c.property⟩ v = (mu c : cyclotomicClosure) • v := by
    rw [CyclotomicLinearCharacter.representation_apply]
    congr 1
    apply Subtype.ext
    rw [LinearCharacterGalois.closure_coe, LinearCharacterGalois.closure_coe]
    exact congrArg (fun z : ℂˣ => (z : ℂ))
      ((hY ⟨c, hCM c.property⟩).trans (hcentral c).symm)
  let P := cyclotomicMatchedPairOfRepresentations T H rho alpha geo R
    (CyclotomicLinearCharacter.representation Y) hnormal hafford mu
    (FiniteCyclicCentralCharacter.scalar T hZT rho R hnormal) hscalar
    (by
      intro sigma hsigma
      have hfix : FixesFieldInCyclotomicClosure K sigma := by
        simpa only [halpha] using hsigma
      obtain ⟨ret, _⟩ := CyclotomicFixedReturns.commonReturn T (Irr.ofOrdinary rho)
        X R hR H Y K hXField hYField sigma hfix
      exact ⟨ret⟩)
  exact ⟨P, rfl, halpha, rfl, HEq.rfl, rfl, HEq.rfl⟩

end Feit.B3ExceptionalMatchedR40
