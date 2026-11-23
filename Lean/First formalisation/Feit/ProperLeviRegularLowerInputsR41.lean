import Feit.ProperLeviRegularCarrierR41

/-! The original lower action and proper Levi give the remaining lower
inputs of the retained common-cover endpoint. The equivalence is the one
selected by the carrier theorem; no new lower character is chosen. -/
noncomputable section
set_option Elab.async false
namespace Feit.ProperLeviRegularLowerInputsR41

/-- The same original lower Levi and character satisfy the literal
intersection, properness and invariance inputs of CommonCover135. -/
theorem original_lower_inputs
    {S A J I : Type} [Group S] [Group A] [Group J]
    (j : S →* A) (hj : Function.Injective j) (rho : A →* MulAut S)
    (hsquare : ∀ g n, j (rho g n) = g * j n * g⁻¹)
    (q : A →* J) (B0 : Subgroup A) (hker : q.ker = j.range)
    (hquot : ∀ g : A, ∃ b : B0, q b.val = q g)
    (chi : Irr S) (beta : Irr (B0.comap j))
    (rhoM : B0 →* MulAut (B0.comap j))
    (hwhole : ∀ b : B0, Irr.automorphism (rho b.val) chi = chi ↔
      Irr.automorphism (rhoM b) beta = beta)
    (hMsquare : ∀ (b : B0) (m : B0.comap j),
      j (rhoM b m).val = b.val * j m.val * b.val⁻¹)
    (label : Irr S → I)
    (hseries : ∀ v : MulAut S, v ∈ rho.range ↔
      label (Irr.automorphism v chi) = label chi)
    (hkernelB : rho.ker ≤ B0) (hMproper : B0.comap j < ⊤) :
    letI : j.range.Normal := EmbeddedNormalFiberCoordinatesR8.range_normal j rho hsquare
    let U := RegularExtensionCharacterStabilizersR8.upper S A rho chi
    let B := RegularExtensionCharacterStabilizersR8.lower S A rho chi B0
    let eN := EmbeddedNormalFiberCoordinatesR8.rangeEquiv j hj
    U = j.range ⊔ B ∧
      U.map rho = SelectorStabilizerGeometryR2.automorphisms chi ∧
      Subgroup.centralizer (j.range : Set A) ≤ B ∧
      j.range ⊓ B < j.range ∧
      (∀ g n, eN (rho g n) = conjugationAction j.range g (eN n)) ∧
      (∀ b : B, Irr.automorphism (rho b.val) chi = chi) ∧
      ∃ eM : B0.comap j ≃* (j.range ⊓ B : Subgroup A),
        (∀ m : B0.comap j, (eM m).val = j m.val) ∧
        (∀ (b : B) (m : B0.comap j),
          beta (eM.symm (CoprimeMultiplicitySourceGeometryR2.intersectionAction
            j.range B b (eM m))) = beta m) := by
  letI : j.range.Normal := EmbeddedNormalFiberCoordinatesR8.range_normal j rho hsquare
  let U := RegularExtensionCharacterStabilizersR8.upper S A rho chi
  let B := RegularExtensionCharacterStabilizersR8.lower S A rho chi B0
  obtain ⟨hU, hBeta, hpre, hC, himage, eM, hmem⟩ :=
    ProperLeviRegularCarrierR41.original_stabilizer_geometry
      j hj rho hsquare q B0 hker hquot chi beta rhoM hwhole label hseries hkernelB
  have hproper : j.range ⊓ B < j.range := by
    refine lt_iff_le_and_ne.mpr ⟨inf_le_left, ?_⟩
    intro heq
    have htop : B0.comap j = ⊤ := by
      apply top_unique
      intro n hn
      have hx : j n ∈ j.range ⊓ B := heq.symm ▸ (show j n ∈ j.range from ⟨n, rfl⟩)
      exact hx.2.2
    exact (ne_of_lt hMproper) htop
  have hfix : ∀ b : B, Irr.automorphism (rho b.val) chi = chi :=
    fun b => b.property.1
  refine ⟨hU, himage, hC, hproper,
    EmbeddedNormalFiberCoordinatesR8.range_action j hj rho hsquare,
    hfix, eM, hmem, ?_⟩
  intro b m
  let b0 : B0 := ⟨b.val, b.property.2⟩
  have hb : Irr.automorphism (rhoM b0) beta = beta :=
    (hwhole b0).mp (hfix b)
  have htransport :
      eM.symm (CoprimeMultiplicitySourceGeometryR2.intersectionAction
        j.range B b (eM m)) = rhoM b0 m := by
    apply eM.injective
    rw [MulEquiv.apply_symm_apply]
    apply Subtype.ext
    calc
      (CoprimeMultiplicitySourceGeometryR2.intersectionAction j.range B b (eM m)).val =
          b.val * (eM m).val * b.val⁻¹ := rfl
      _ = b.val * j m.val * b.val⁻¹ := by rw [hmem]
      _ = j (rhoM b0 m).val := (hMsquare b0 m).symm
      _ = (eM (rhoM b0 m)).val := (hmem (rhoM b0 m)).symm
  rw [htransport]
  have hvalue := congrArg (fun z : Irr (B0.comap j) => z (rhoM b0 m)) hb
  rw [Irr.automorphism_apply, MulEquiv.symm_apply_apply] at hvalue
  exact hvalue.symm

end Feit.ProperLeviRegularLowerInputsR41
