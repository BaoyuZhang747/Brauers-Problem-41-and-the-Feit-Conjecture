import Feit.C2RegularLowerCharacterR40
import Feit.C2RegularMatchedR40
import Feit.C2RegularCentralMultiplicityR40
import Feit.InductionTransport

/-! Original first-eight regular data give one actual matched pair.
Only the original U Whittaker multiplicity is supplied. The selected H/Y/alpha
are transported together, and their enlarged multiplicity is derived. -/
noncomputable section
namespace Feit.C2RegularOriginalR40
open CyclicAutomorphismAmbient

variable {N : Type} [Group N] [Finite N]
    (U : Subgroup N) (rho : OrdinaryIrreducibleCharacter N)
    (gamma : MulAut N) (lambda : U →* ℂˣ)
local notation "E" => Ambient gamma
local notation "T" => normal gamma
local notation "rhoN" => OrdinaryIrreducibleCharacter.pullbackOfEquiv rho
  (MulEquiv.symm (normalEquiv gamma))

/-- The original root line and regular constituent yield the same lower and upper pair. -/
theorem exists_original_pair
    (hZ : Nat.card (Subgroup.center N) = 2) (hU : Odd (Nat.card U))
    (hUstable : ∀ q : Subgroup.zpowers gamma, ∀ u : U, q.val (u : N) ∈ U)
    (hZfixed : ∀ q : Subgroup.zpowers gamma, ∀ z : Subgroup.center N,
      q.val (z : N) = (z : N))
    (hline : ∀ q : Subgroup.zpowers gamma, ∀ u : U,
      lambda ⟨q.val (u : N), hUstable q u⟩ = lambda u)
    (houter : ∀ q : Subgroup.zpowers gamma,
      q.val ∈ (MulAut.conj : N →* MulAut N).range → q = 1)
    (hcard : 2 * Nat.card U < Nat.card N)
    (hfield : rho.field ≤ characterField (fun u => (lambda u : ℂ)))
    (hinv : ∀ n : N, rho.character (gamma n) = rho.character n)
    (hWhittaker : characterInnerProduct rho.character
      (inducedCharacterFunction U (fun u => (lambda u : ℂ))) = 1)
    (hB : BrauerRealisationInput E) :
    ∃ H : Subgroup E, ∃ Y : H →* ℂˣ,
      ∃ alpha : OrdinaryIrreducibleCharacter (T ⊓ H : Subgroup E),
      ∃ P : CyclotomicMatchedPairData T H rhoN (conjugationImage T),
        H.comap SemidirectProduct.inl = Subgroup.center N ⊔ U ∧
        alpha.field = characterField (fun u => (lambda u : ℂ)) ∧
        P.alpha = alpha ∧ P.lowerDimension = 1 ∧
        (∀ n : N, (P.upper.character (SemidirectProduct.inl n) : ℂ) = rho.character n) ∧
        (∀ h : H, (P.lower.character h : ℂ) = (Y h : ℂ)) ∧
        (∀ z : Subgroup.center N, ∀ u : U, ∀ q : Subgroup.zpowers gamma,
          ∃ h : H, (h : E) = SemidirectProduct.inl ((z : N) * (u : N)) *
            SemidirectProduct.inr q ∧ Y h = rho.centralCharacter z * lambda u) := by
  classical
  have hLower := C2RegularLowerCharacterR40.exists_lower_character U rho hZ hU
    lambda (Subgroup.zpowers gamma).subtype hUstable hZfixed hline houter hcard
  rw [SemidirectProduct.range_inl_eq_ker_rightHom] at hLower
  obtain ⟨H, Y, alpha, geo, hcomap, _, hafield, hYfield, hY, hvalue⟩ := hLower
  have hYcentral (z : Subgroup.center N) : ∃ h : H,
      (h : E) = SemidirectProduct.inl (z : N) ∧ Y h = rho.centralCharacter z := by
    obtain ⟨h, hh, hYh⟩ := hvalue z 1 1
    refine ⟨h, ?_, ?_⟩
    · simpa only [OneMemClass.coe_one, mul_one, map_one] using hh
    · simpa only [map_one, mul_one] using hYh
  obtain ⟨e, he, beta, hbeta, _⟩ :=
    C2RegularCentralLineR40.exists_central_line U rho hZ hU lambda
  let M : Subgroup N := Subgroup.center N ⊔ U
  let L : Subgroup T := H.subgroupOf T
  let e0 : N ≃* T := normalEquiv gamma
  have hmem (n : N) : e0 n ∈ L ↔ n ∈ M := by
    change (SemidirectProduct.inl n : E) ∈ H ↔ n ∈ M
    change n ∈ H.comap SemidirectProduct.inl ↔ n ∈ M
    rw [hcomap]
  let eM : M ≃* L := InductionTransport.subgroupEquiv e0 M L hmem
  let psi : L → ℂ := fun c => (Y ⟨((c : T) : E), c.property⟩ : ℂ)
  have hpsi (m : M) : psi (eM m) = (beta m : ℂ) := by
    obtain ⟨⟨z, u⟩, rfl⟩ := e.surjective m
    obtain ⟨h, hh, hYh⟩ := hvalue z u 1
    have hh' : (h : E) = SemidirectProduct.inl ((z : N) * (u : N)) := by
      simpa only [map_one, mul_one] using hh
    have hm : (⟨((eM (e (z, u)) : T) : E), (eM (e (z, u))).property⟩ : H) = h := by
      apply Subtype.ext
      change SemidirectProduct.inl (e (z, u) : N) = (h : E)
      exact (congrArg (SemidirectProduct.inl : N →* E) (he z u)).trans hh'.symm
    change (Y ⟨((eM (e (z, u)) : T) : E), (eM (e (z, u))).property⟩ : ℂ) = _
    rw [hm, hYh, hbeta]
  have hrho (n : N) : (rhoN).character (e0 n) = rho.character n := by
    change rho.character ((normalEquiv gamma).symm (normalEquiv gamma n)) = _
    rw [MulEquiv.symm_apply_apply]
  have hind (n : N) : inducedCharacterFunction L psi (e0 n) =
      inducedCharacterFunction M (fun m => (beta m : ℂ)) n := by
    have h := InductionTransport.induced e0 M L hmem psi n
    have hfun : (fun m => psi (InductionTransport.subgroupEquiv e0 M L hmem m)) =
        fun m => (beta m : ℂ) := funext hpsi
    rw [hfun] at h
    exact h.symm
  have hmult : characterInnerProduct ((rhoN).character)
      (inducedCharacterFunction (H.subgroupOf T)
        (fun c => (Y ⟨((c : T) : E), c.property⟩ : ℂ))) = 1 := by
    change characterInnerProduct ((rhoN).character) (inducedCharacterFunction L psi) = 1
    rw [← VirtualFiberProduct.pairing_comp_equiv e0]
    have hrhofun : (fun n => (rhoN).character (e0 n)) = rho.character := funext hrho
    have hindfun : (fun n => inducedCharacterFunction L psi (e0 n)) =
        inducedCharacterFunction M (fun m => (beta m : ℂ)) := funext hind
    rw [hrhofun, hindfun]
    exact (C2RegularCentralMultiplicityR40.induced_pairing_eq U rho lambda e he beta hbeta).trans
      hWhittaker
  have hfieldalpha : rho.field ≤ alpha.field := by
    rw [hafield]
    exact hfield
  obtain ⟨P, hPa, hPd, hPupper, hPlower⟩ :=
    C2RegularMatchedR40.exists_same_pair gamma rho H Y alpha geo hY hYfield
      hYcentral houter hfieldalpha hinv hmult hB
  exact ⟨H, Y, alpha, P, hcomap, hafield, hPa, hPd, hPupper, hPlower, hvalue⟩

end Feit.C2RegularOriginalR40
