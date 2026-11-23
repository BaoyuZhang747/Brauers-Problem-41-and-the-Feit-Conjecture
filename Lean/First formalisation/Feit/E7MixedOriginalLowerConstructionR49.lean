import Feit.E7MixedOriginalLowerLineR49
import Feit.E7MixedOriginalBaseLineR49

/-! Assemble the mixed E7 lower construction on the SAME original carrier.
The ordinary B-line and its nonsplit power compatibility are constructed
from the original three cyclic factors and h^f=c^(mj). The result retains
the displayed Q formula and a genuine line on the exact central cover.
Original subgroup/quotient dictionaries and cyclotomic root periods remain
explicit; neither an extension nor a projective factor law is an input. -/
noncomputable section
namespace Feit.E7MixedOriginalLowerConstructionR49
open CentralCocycleExtension E7MixedQuotientCocycleR48

theorem exists_original_lower_construction
    {A Z K C U T : Type*} [Group A] [CommGroup Z] [CommGroup K]
    [Group C] [Group U] [Group T]
    (N : Subgroup A) [N.Normal] (f : ℕ) (hf : 2 ∣ f)
    (model : (A ⧸ N) ≃* C2 × Cf f) (s : Z) (hs : s^2=1)
    (B : Subgroup A) [B.Normal] (h : A)
    (hB : ∀ b : B, (model (QuotientGroup.mk' N b.val)).2 = 1)
    (hhfield : (model (QuotientGroup.mk' N h)).2 = Multiplicative.ofAdd (1 : ZMod f))
    (hhdiagonal : (model (QuotientGroup.mk' N h)).1 = 1)
    (L : Subgroup B) (c u delta : B) (hBL : L ⊔ Subgroup.zpowers delta = ⊤)
    (hLfix : ∀ l : L, conjugationAction B h l.val = l.val)
    (hLdiagonal : ∀ l : L, (model (QuotientGroup.mk' N l.val.val)).1 = 1)
    (hdeltaDiagonal : (model (QuotientGroup.mk' N delta.val)).1 =
      Multiplicative.ofAdd (1 : ZMod 2))
    (p : ℕ) (hp : 0 < p) (hdelta : conjugationAction B h delta = delta^p)
    (e : B ≃* C × (U × T)) (c0 : C) (u0 : U) (d0 : T)
    (hc : e c=(c0,1,1)) (hu : e u=(1,u0,1)) (hd : e delta=(1,1,d0))
    (hcgen : ∀ x : C, x∈Subgroup.zpowers c0)
    (hugen : ∀ x : U, x∈Subgroup.zpowers u0)
    (hdgen : ∀ x : T, x∈Subgroup.zpowers d0)
    (iota : Z →* K) (zeta xi eta omega : K)
    (hzc : zeta^orderOf c0=1) (hxu : xi^orderOf u0=1) (hed : eta^orderOf d0=1)
    (heta : eta^(p-1)=iota s)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' B h) = ⊤)
    (horder : orderOf (QuotientGroup.mk' B h)=f)
    (m j : ℕ) (hpower : CyclicQuotientActionExtension.powerElement B h=c^(m*j))
    (homega : omega^f=zeta^(m*j)) :
    ∃ (Q : A → K) (Y : Extension N (originalCocycle f hf model s hs) →* K),
      Q 1 = 1 ∧
      (∀ x y, Q x * Q y =
        iota (originalCocycle f hf model s hs
          (QuotientGroup.mk' N x) (QuotientGroup.mk' N y)) * Q (x*y)) ∧
      Q c.val=zeta ∧ Q u.val=xi ∧ Q delta.val=eta ∧ Q h=omega ∧
      (∀ r t v k : ℕ, Q ((c.val^r*u.val^t*delta.val^v)*h^k)=
        zeta^r*xi^t*eta^v*omega^k) ∧
      (∀ x, Y x=iota x.scalar*Q x.base) := by
  obtain ⟨beta,hbc,hbu,hbd,_⟩ := E7MixedOriginalBaseLineR49.exists_original_base_line
    e c u delta c0 u0 d0 hc hu hd hcgen hugen hdgen zeta xi eta hzc hxu hed
  have hbpower : omega^orderOf (QuotientGroup.mk' B h)=
      beta (CyclicQuotientActionExtension.powerElement B h) := by
    rw [horder,hpower,map_pow,hbc]
    exact homega
  obtain ⟨Q,Y,hQ1,hQmul,hQB,hQh,hY⟩ :=
    E7MixedOriginalLowerLineR49.exists_original_lower_line
      N f hf model s hs B h hB hhfield hhdiagonal L delta hBL hLfix hLdiagonal
      hdeltaDiagonal p hp hdelta iota beta eta hbd heta hgen omega hbpower
  refine ⟨Q,Y,hQ1,hQmul,(hQB c).trans hbc,(hQB u).trans hbu,
    (hQB delta).trans hbd,hQh,?_,hY⟩
  intro r t v k
  have he := E7MixedOriginalLowerLineR49.original_monomial_value
    N f hf model s hs B h hB hhdiagonal iota beta Q hQ1 hQmul hQB
    omega hQh c u delta r t v k
  simpa only [hbc,hbu,hbd] using he

#check exists_original_lower_construction
end Feit.E7MixedOriginalLowerConstructionR49
