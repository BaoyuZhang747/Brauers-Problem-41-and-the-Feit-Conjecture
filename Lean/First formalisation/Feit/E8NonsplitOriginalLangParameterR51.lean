import Feit.E8RealOddOriginalLangFixedR50

/-! The original nonsplit E6*A2 parameter and its rational inverter.
The SAME Lang witness in the connected derived E7 Levi produces both.
Only the positive Frobenius and its actual finite-model square are used.
The root-coordinate inversion of the original order-three parameter and
the chosen representative's positive-field fixedness remain original
geometric inputs, not a supplied rational parameter or rational inverter. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8NonsplitOriginalLangParameterR51
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open FiniteModelSteinbergGeneralR11

theorem original_parameter_and_inverter_of_lang
    {N : Type} [Group N] (Fp : N →* N) (X : Subgroup N)
    (s n a : N) (hs : s ∈ X) (hn : n ∈ X) (ha : a ∈ X)
    (p : ℕ) (hp : 3 ∣ p + 1) (hs3 : s ^ 3 = 1)
    (hFps : Fp s = s ^ p) (hFpn : Fp n = n)
    (hinverse : n * s * n⁻¹ = s⁻¹) (hLang : a⁻¹ * Fp a = n) :
    let s0 := a * s * a⁻¹
    let w0 := a * n * a⁻¹
    s0 ∈ X ∧ w0 ∈ X ∧ Fp s0 = s0 ∧ Fp w0 = w0 ∧
      w0 * s0 * w0⁻¹ = s0⁻¹ := by
  have hFa : Fp a = a * n := by
    calc
      Fp a = a * (a⁻¹ * Fp a) := by group
      _ = a * n := by rw [hLang]
  have hps : s ^ p = s⁻¹ := by
    apply eq_inv_iff_mul_eq_one.mpr
    rw [← pow_succ]
    obtain ⟨k, hk⟩ := hp
    rw [hk, pow_mul, hs3, one_pow]
  have hni : n * s⁻¹ * n⁻¹ = s := by
    have h := congrArg (fun x : N => x⁻¹) hinverse
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using h
  dsimp only
  refine ⟨X.mul_mem (X.mul_mem ha hs) (X.inv_mem ha),
    X.mul_mem (X.mul_mem ha hn) (X.inv_mem ha), ?_, ?_, ?_⟩
  · rw [map_mul, map_mul, map_inv, hFa, hFps, hps]
    calc
      a * n * s⁻¹ * (a * n)⁻¹ = a * (n * s⁻¹ * n⁻¹) * a⁻¹ := by group
      _ = a * s * a⁻¹ := by rw [hni]
  · rw [map_mul, map_mul, map_inv, hFa, hFpn]
    group
  · calc
      (a * n * a⁻¹) * (a * s * a⁻¹) * (a * n * a⁻¹)⁻¹ =
          a * (n * s * n⁻¹) * a⁻¹ := by group
      _ = a * s⁻¹ * a⁻¹ := by rw [hinverse]
      _ = (a * s * a⁻¹)⁻¹ := by group

theorem original_exists_parameter_and_inverter
    (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L] [IsAlgClosed L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigmaX : End G)
    {N : Type} [Group N] (X : Subgroup N)
    (eX : (base L ⟶ G.X) ≃* X) (Fp : N →* N)
    (hforward : ∀ x, (eX (pointEnd L sigmaX x) : N) = Fp (eX x))
    (hLang : LangStatement)
    (hDomain : FiniteModelSteinbergR11.Domain F L G sigmaX)
    (s n : N) (hs : s ∈ X) (hn : n ∈ X)
    (p : ℕ) (hp : 3 ∣ p + 1) (hs3 : s ^ 3 = 1)
    (hFps : Fp s = s ^ p) (hFpn : Fp n = n)
    (hinverse : n * s * n⁻¹ = s⁻¹) :
    ∃ a : N, a ∈ X ∧ a⁻¹ * Fp a = n ∧
      (a * s * a⁻¹) ∈ X ∧ (a * n * a⁻¹) ∈ X ∧
      Fp (a * s * a⁻¹) = a * s * a⁻¹ ∧
      Fp (a * n * a⁻¹) = a * n * a⁻¹ ∧
      (a * n * a⁻¹) * (a * s * a⁻¹) * (a * n * a⁻¹)⁻¹ =
        (a * s * a⁻¹)⁻¹ := by
  obtain ⟨a, ha, hLa⟩ := E8RealOddOriginalLangFixedR50.original_kernel_lang
    F L G sigmaX X eX Fp hforward hLang hDomain n hn
  exact ⟨a, ha, hLa, original_parameter_and_inverter_of_lang
    Fp X s n a hs hn ha p hp hs3 hFps hFpn hinverse hLa⟩

end Feit.E8NonsplitOriginalLangParameterR51
