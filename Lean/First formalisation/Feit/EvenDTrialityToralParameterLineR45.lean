import Feit.EvenDTrialityToralOriginalLiftsR44
import Feit.EvenDTrialityA2FieldsR44
import Feit.ComponentCharacterStabilizer
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! The original toral O14 lower-character binding. The original correction
relations first put v and gamma in the centralizer of the SAME twisting w.
Only this centralizer is allowed to act on the finite twisted torus and its
dual. An injective dual-point dictionary transports the original parameter
relations to that finite torus. Published torus-character duality covariance
then proves invariance of eta_s under the original corrected field and graph
operators, and hence under their literal generated actor B.

Root covariance is written with the contragredient inverse. The positive
field map on torus points is only a homomorphism, not an automorphism of an
algebraic group. Its corrected restriction is the actual supplied finite
actor. This does not assume eta invariance, a new character, or a faithful
actor image. The finite twisted-torus source dictionary and universal
pairing covariance remain precise established inputs (ED4-P5/P6); their
application must use the same t,w and original torus as the geometry. -/

noncomputable section
set_option Elab.async false
namespace Feit.EvenDTrialityToralParameterLineR45

variable {E Q P : Type} [Group E] [Group Q] [MulAction E P]

/-- An operator commuting with w preserves the original twisted torus
source; the singleton centralizer keeps that source domain explicit. -/
abbrev torusOperators (w : E) : Subgroup E := Subgroup.centralizer ({w} : Set E)

private theorem mem_torusOperators {g w : E} (h : Commute g w) :
    g ∈ torusOperators w := by
  exact Subgroup.mem_centralizer_singleton_iff.mpr h.eq

/-- Derive original eta invariance from the SAME finite dual parameter,
then close under the original generators. Neither final invariance nor
any manuscript O13 relation is an input. -/
theorem original_lower_line_invariant
    (pi : E →* Q) (t : P) (F : P → P) (hF : Function.Injective F)
    (hcov : ∀ (g : E) (x : P), F (g • x)=g • F x)
    (hregular : ∀ g, pi g=1 → g • t=t → g=1)
    (gamma v w : E) (r : ℕ)
    (hgamma : gamma • t=t) (hgraph : (pi gamma)^3=1)
    (hvW : pi v=1) (hwW : pi w=1)
    (hv : v • F t=t) (hw : w • F^[r] t=t)
    {D T B : Type} [Group T] [Group B]
    [MulAction (torusOperators w) D]
    (eD : D → P) (heD : Function.Injective eD)
    (hDroot : ∀ (g : torusOperators w) d, eD (g • d)=(g : E) • eD d)
    (FD : D → D) (hDfield : ∀ d, eD (FD d)=F (eD d))
    (d : D) (hd : eD d=t)
    (rootT : torusOperators w →* MulAut T) (fieldT : T →* T)
    (parameterLine : D → (T →* ℂˣ))
    (hpairRoot : ∀ (g : torusOperators w) d x,
      parameterLine (g • d) x=parameterLine d (rootT (g⁻¹) x))
    (hpairField : ∀ d x, parameterLine (FD d) x=parameterLine d (fieldT x))
    (action : B →* MulAut T) (sigmaB gammaB : B)
    (hgenerate : Subgroup.zpowers sigmaB ⊔ Subgroup.zpowers gammaB=⊤)
    (hactualField : ∀ (v0 : torusOperators w), (v0 : E)=v → ∀ x,
      action sigmaB x=rootT (v0⁻¹) (fieldT x))
    (hactualGraph : ∀ (g0 : torusOperators w), (g0 : E)=gamma → ∀ x,
      action gammaB x=rootT (g0⁻¹) x) :
    gamma^3=1 ∧ gamma*v=v*gamma ∧ v^r=w ∧
    ∀ b x, parameterLine d (action b x)=parameterLine d x := by
  obtain ⟨hc,hcomm,hpower⟩ := EvenDTrialityToralOriginalLiftsR44.original_relations
    pi t F hF hcov hregular gamma v w r hgamma hgraph hvW hwW hv hw
  have hvw : Commute v w := by rw [← hpower]; exact Commute.self_pow v r
  have hgw : Commute gamma w := by
    rw [← hpower]
    exact (show Commute gamma v from hcomm).pow_right r
  let v0 : torusOperators w := ⟨v,mem_torusOperators hvw⟩
  let g0 : torusOperators w := ⟨gamma,mem_torusOperators hgw⟩
  have hFDcov (g : torusOperators w) (u : D) : FD (g • u)=g • FD u := by
    apply heD
    rw [hDfield,hDroot,hcov,hDroot,hDfield]
  have hvg : v0 • FD d=d := by
    apply heD
    rw [hDroot,hDfield,hd]
    exact hv
  have hgg : g0 • d=d := by
    apply heD
    rw [hDroot,hd]
    exact hgamma
  have hsigma (x : T) : parameterLine d (action sigmaB x)=parameterLine d x := by
    rw [hactualField v0 rfl, ← hpairRoot, ← hpairField, hFDcov, hvg]
  have hgam (x : T) : parameterLine d (action gammaB x)=parameterLine d x := by
    rw [hactualGraph g0 rfl, ← hpairRoot, hgg]
  let eta := OrdinaryIrreducibleCharacter.ofLinearCharacter (parameterLine d)
  let St : Subgroup B := eta.automorphismStabilizer.comap action
  have hs : sigmaB ∈ St := by
    intro x
    simpa only [eta, OrdinaryIrreducibleCharacter.ofLinearCharacter_character]
      using congrArg (fun z : ℂˣ => (z : ℂ)) (hsigma x)
  have hg : gammaB ∈ St := by
    intro x
    simpa only [eta, OrdinaryIrreducibleCharacter.ofLinearCharacter_character]
      using congrArg (fun z : ℂˣ => (z : ℂ)) (hgam x)
  have hle : (⊤ : Subgroup B) ≤ St := by
    rw [← hgenerate]
    exact sup_le (Subgroup.zpowers_le.mpr hs) (Subgroup.zpowers_le.mpr hg)
  refine ⟨hc,hcomm,hpower,?_⟩
  intro b x
  have hb := hle (show b ∈ (⊤ : Subgroup B) from Subgroup.mem_top b) x
  apply Units.ext
  simpa only [eta, OrdinaryIrreducibleCharacter.ofLinearCharacter_character] using hb

end Feit.EvenDTrialityToralParameterLineR45
