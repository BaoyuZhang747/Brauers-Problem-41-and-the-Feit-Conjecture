import Feit.CyclicNormCocycle
import Mathlib.Algebra.Group.Subgroup.Ker

/-! Original mixed lower Galois matching. A fixed factor makes sigma(Q)/Q
a genuine line. On the SAME carrier B<h>, this line is determined by B
and h. The retained cyclic-cocycle theorem then extends one selected
generator return across the actual finite Galois quotient. -/
noncomputable section
namespace Feit.E7MixedOriginalLowerGaloisR49

variable {A K : Type*} [Group A] [CommGroup K]

def ratio (Q : A → K) (hQ1 : Q 1=1) (alpha : A → A → K)
    (hQmul : ∀ x y, Q x*Q y=alpha x y*Q (x*y))
    (sigma : MulAut K) (hfix : ∀ x y, sigma (alpha x y)=alpha x y) : A →* K where
  toFun x := sigma (Q x)/Q x
  map_one' := by rw [hQ1,map_one,div_self']
  map_mul' x y := by
    have he : Q (x*y)=(alpha x y)⁻¹*(Q x*Q y) := by
      rw [hQmul,inv_mul_cancel_left]
    change sigma (Q (x*y))/Q (x*y)=(sigma (Q x)/Q x)*(sigma (Q y)/Q y)
    rw [he,map_mul,map_inv,hfix,map_mul]
    rw [mul_div_mul_left_eq_div, mul_div_mul_comm]

theorem return_of_generator
    (Q : A → K) (hQ1 : Q 1=1) (alpha : A → A → K)
    (hQmul : ∀ x y, Q x*Q y=alpha x y*Q (x*y))
    (sigma : MulAut K) (hfix : ∀ x y, sigma (alpha x y)=alpha x y)
    (B : Subgroup A) (h : A) (hgen : B ⊔ Subgroup.zpowers h=⊤)
    (hB : ∀ b : B, sigma (Q b.val)=Q b.val)
    (nu : A →* K) (hnuB : ∀ b : B, nu b.val=1)
    (hh : sigma (Q h)/Q h=nu h) :
    ∀ a, sigma (Q a)=Q a*nu a := by
  let R := ratio Q hQ1 alpha hQmul sigma hfix
  have hBR : B≤R.eqLocus nu := by
    intro b hb
    change sigma (Q b)/Q b=nu b
    rw [hB ⟨b,hb⟩,div_self',hnuB ⟨b,hb⟩]
  have hhR : h∈R.eqLocus nu := hh
  have hall : (⊤ : Subgroup A)≤R.eqLocus nu := by
    rw [←hgen]
    exact sup_le hBR (Subgroup.zpowers_le.mpr hhR)
  intro a
  have he : sigma (Q a)/Q a=nu a := hall (show a∈(⊤ : Subgroup A) from trivial)
  exact div_eq_iff_eq_mul'.mp he

theorem scalar_ratio_cocycle {Gamma : Type*} [Group Gamma]
    (action : Gamma →* MulAut K) (omega : K) :
    CyclicNormCocycle.IsCocycle action (fun sigma => action sigma omega/omega) := by
  intro sigma tau
  change action (sigma*tau) omega/omega=
    (action sigma omega/omega)*action sigma (action tau omega/omega)
  rw [map_mul,MulAut.mul_apply,map_div]
  exact div_eq_div_mul_div _ _ _

theorem all_original_returns {Gamma E : Type*} [Group Gamma] [Group E]
    (action : Gamma →* MulAut K)
    (Q : A → K) (hQ1 : Q 1=1) (alpha : A → A → K)
    (hQmul : ∀ x y, Q x*Q y=alpha x y*Q (x*y))
    (hfix : ∀ sigma x y, action sigma (alpha x y)=alpha x y)
    (B : Subgroup A) (h : A) (hgen : B ⊔ Subgroup.zpowers h=⊤)
    (hB : ∀ sigma, ∀ b : B, action sigma (Q b.val)=Q b.val)
    (nu : Gamma → (A →* K)) (hnuB : ∀ sigma, ∀ b : B, nu sigma b.val=1)
    (hnucocycle : CyclicNormCocycle.IsCocycle action (fun sigma => nu sigma h))
    (restriction : Gamma →* E) (tau : Gamma)
    (hcyclic : Subgroup.zpowers (restriction tau)=⊤)
    (htau : action tau (Q h)/Q h=nu tau h)
    (hkerQ : ∀ sigma, restriction sigma=1 → action sigma (Q h)=Q h)
    (hkerNu : ∀ sigma, restriction sigma=1 → nu sigma h=1) :
    ∀ sigma a, action sigma (Q a)=Q a*nu sigma a := by
  have he : (fun sigma => action sigma (Q h)/Q h)=(fun sigma => nu sigma h) :=
    CyclicNormCocycle.eq_of_generator_and_kernel action _ _
      (scalar_ratio_cocycle action (Q h)) hnucocycle restriction tau hcyclic htau
      (by intro sigma hs;rw [hkerQ sigma hs,div_self',hkerNu sigma hs])
  intro sigma
  exact return_of_generator Q hQ1 alpha hQmul (action sigma) (hfix sigma)
    B h hgen (hB sigma) (nu sigma) (hnuB sigma) (congrFun he sigma)

#check ratio
#check return_of_generator
#check scalar_ratio_cocycle
#check all_original_returns
end Feit.E7MixedOriginalLowerGaloisR49
