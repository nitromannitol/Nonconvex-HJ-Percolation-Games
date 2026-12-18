import FiniteRange.Games.Assembly.LineFixedOrderCase
import FiniteRange.Games.Assembly.LineScaleChoice

/-! L8 fixed order, full actual deterministic event implication of the
paper. Choose the finite hull and all constants before R. For every
large R the original ordered contact and simultaneous exterior estimates
contradict the arbitrarily late low horizon observations at k. -/
open Set Filter Topology FiniteRange.Shared
namespace FiniteRange.Games
noncomputable section

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- Finite integer dependence balls for integer speed D. -/
def lineBall (D : ℕ) (x : ℤ) (n : ℕ) : Finset ℤ := Finset.Icc (x-(D*n:ℕ)) (x+(D*n:ℕ))

theorem lineBall_mem (hdist : ∀ x y : ℤ, dist x y=|((y-x:ℤ):ℝ)|)
    (D : ℕ) (x y : ℤ) (n : ℕ) : y∈lineBall D x n ↔ dist y x≤(D:ℝ)*n := by
  rw [lineBall,Finset.mem_Icc,dist_comm,hdist,abs_le]
  push_cast
  constructor
  · rintro ⟨h₁,h₂⟩
    have h₁' : -((D:ℝ)*n)≤(y-x:ℤ) := by exact_mod_cast (show -((D*n:ℕ):ℤ)≤y-x by omega)
    have h₂' : ((y-x:ℤ):ℝ)≤(D:ℝ)*n := by exact_mod_cast (show y-x≤((D*n:ℕ):ℤ) by omega)
    push_cast at h₁' h₂'
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨h₁,h₂⟩
    have h₁' : -((D*n:ℕ):ℤ)≤y-x := by exact_mod_cast h₁
    have h₂' : y-x≤((D*n:ℕ):ℤ) := by exact_mod_cast h₂
    omega

namespace Game

/-- The rank-one one-sided, no-chance exterior contradiction of L8.
Only constants fixed independently of the sample enter the exterior
test. The actual A_R witness, with its stationary-plan dichotomy,
cannot coexist with arbitrarily late values below u<k₁ at k. -/
theorem fixed_order_line_exterior (rule : Rule) (hfixed : rule≠.fair)
    (h : ℝ→ℝ) {D : ℕ} (hD : 1≤D) {k : ℤ} (hk : 1≤k)
    {C M u k₁ k₂ b c : ℝ} (hC : 0≤C) (hM : 0≤M)
    (h₀ : h 0≤b) (hu : u<k₁) (h₁₂ : k₁<k₂) (h₂b : k₂<b) (hbc : b<c)
    (hdist : ∀ x y : ℤ, dist x y=|((y-x:ℤ):ℝ)|) :
    ∃ A ξ γ τ₀ : ℝ, 0<A ∧ 0<ξ ∧ 0<γ ∧ 0<τ₀ ∧
      ∀ᶠ R : ℝ in atTop, ∀ (G : Game ℤ I J),
        (∀ x i j, dist (G.next x i j) x≤D) → (∀ x i j, |G.reward x i j|≤M) →
        ∀ W : ℤ→ℝ, G.IsLineContact rule D c R 0 (fun x z => k≤z-x) (fun x z => C*((z-x:ℤ):ℝ)) W →
        LineExteriorGood G rule h D A ξ γ τ₀ R →
        (∃ᶠ t : ℕ in atTop, G.average rule t k<u) → False := by
  let B := M+|c|+1
  let C₀ := max 1 (max C (max B (2*C*((k:ℝ)+(D:ℝ))+2*B*(k:ℝ))))
  let C₁ := 2*C₀+1
  let A := C₁+1
  let δ := min (1/8) ((c-b)/(512*(D:ℝ)))
  let ξ := min ((c-b)/4) ((b-k₂)/2)
  have hD0 : 0<(D:ℝ) := by exact_mod_cast (show 0<D by omega)
  have hD' : 1≤(D:ℝ) := by exact_mod_cast hD
  have hk' : 1≤(k:ℝ) := by exact_mod_cast hk
  have hB : 0≤B := by dsimp [B]; positivity
  have hBM : M+|c|≤B := by dsimp [B]; linarith
  have hC₀ : 1≤C₀ := le_max_left _ _
  have hC₀C : C≤C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hC₀B : B≤C₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC₀sum : 2*C*((k:ℝ)+(D:ℝ))+2*B*(k:ℝ)≤C₀ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC₁ : 1≤C₁ := by dsimp [C₁]; linarith
  have hA : 2≤A := by dsimp [A]; linarith
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδ' : δ≤1/8 := min_le_left _ _
  have hgap : 4*δ≤(c-b)/(128*(D:ℝ)) := by
    have hh := mul_le_mul_of_nonneg_left (min_le_right (1/8) ((c-b)/(512*(D:ℝ)))) (by norm_num : (0:ℝ)≤4)
    change 4*δ≤_ at hh
    calc
      _ ≤ _ := hh
      _ = _ := by ring
  have hξ : 0<ξ := by unfold ξ; positivity
  have hξ₁ : ξ≤(c-b)/2 := (min_le_left _ _).trans (by linarith)
  have hξ₂ : k₂+ξ≤b := by have hh := min_le_right ((c-b)/4) ((b-k₂)/2); change ξ≤_ at hh; linarith
  obtain ⟨n,q,qm,qp,hlist,hterminal,hq,hqm,hqp,hm,hm',hp,hp'⟩ :=
    line_terminal_body h 0 b C₁ δ hC₁ hδ hδ' h₀
  let J₀ := (2:ℝ)^(n+1)*2
  have hJ : 1≤J₀ := by dsimp [J₀]; linarith only [one_le_pow₀ (show (1:ℝ)≤2 by norm_num) (n := n+1)]
  obtain ⟨a,τ,γ,τ₀,σ,ha,ha',ha'',hτ,hτD,hshort,hγ,hτ₀,hσ,hscales⟩ :=
    choose_line_scales hD' hA hB hC₀ hM hδ hJ (show (0:ℝ)<1/4 by norm_num) hk'
    (k₁ := k₁)
  refine ⟨A,ξ,γ,τ₀,by linarith,hξ,hγ,hτ₀,?_⟩
  filter_upwards [hscales,eventually_gt_atTop (2*(C*((k:ℝ)+(D:ℝ))+2*B*(k:ℝ)+1)),
    eventually_ge_atTop (1:ℝ)] with R hR hlarge hR0 G hmove hpay W hcontact hgood hlow
  obtain ⟨r,hr,hrlo,hrhi,hrJ,hrk,hra,hrt,hE,hER,hBr,hann,houter⟩ := hR
  have hrr : 0<r := by exact_mod_cast hr
  have hAnnR := hann (r:ℝ) (div_le_self hr.le hJ) (le_mul_of_one_le_left hr.le hJ)
  have hrR : (r:ℝ)+(k:ℝ)≤R := by
    have hh := hAnnR.2.2.2.1
    have ht : 0≤(D:ℝ)*(⌊(r:ℝ)/(32*(D:ℝ))⌋₊:ℝ) := by positivity
    linarith only [hh,ht,hrk,hD',hR0]
  have hsmall : C*((k:ℝ)+(D:ℝ))+B*((r:ℝ)+2*(k:ℝ))<R := by linarith only [hBr,hlarge,hR0]
  have hAr : (A+1)*(r:ℝ)<R := by
    have hh := hAnnR.2.2.2.2.1
    linarith only [hh,mul_nonneg hB (show 0≤(⌊(r:ℝ)/(32*(D:ℝ))⌋₊:ℝ) by positivity)]
  have hscale : ∀ l : ℝ, (r:ℝ)/J₀≤l → l≤J₀*(r:ℝ) →
      l+(D:ℝ)*(⌊l/(32*(D:ℝ))⌋₊:ℝ)≤R ∧ (A+1)*l+B*(⌊l/(32*(D:ℝ))⌋₊:ℝ)<R := by
    intro l h₁ h₂
    obtain ⟨_,_,_,hfit,hbudget,_⟩ := hann l h₁ h₂
    exact ⟨hfit.trans (by linarith only [hR0]),hbudget⟩
  obtain ⟨H⟩ := G.fixed_order_contact_case rule hfixed W hD hrr hk hC hB hM hBM hC₀C hC₀B hC₀sum
    (h₁₂.le.trans (h₂b.le.trans hbc.le)) hsmall hrR hrk hAr hscale (by linarith only [hJ]) hdist hmove hpay hcontact
  have hE₁ : (1:ℝ)≤δ*(r:ℝ)/(4*C₀) := (le_max_left _ _).trans hE
  have hEr : (1:ℝ)≤r := by exact_mod_cast (show 1≤r by omega)
  apply line_case_contradiction G rule h hD' hM (by linarith only [hC₀] : 0<C₀) hC₁ (by unfold C₁; linarith)
    (rA := A) rfl hδ hδ' hrr hEr hE₁ ha ha' ha'' hτ hk hrk (by linarith only [hrt] : 1≤τ*(a*r)) hra hτD hshort
    h₁₂.le hu hbc hξ₁ hξ₂ hrJ hgap
    (by simpa using hlist) (by simpa using hterminal) hq hqm hqp hm hm' hp hp' hdist hmove hpay
    (lineBall D) (fun x t y => lineBall_mem hdist D x y t) (fun l h₁ h₂ => by obtain ⟨h₃,h₄,h₅,_,_,_⟩ := hann l h₁ h₂; exact ⟨h₃,h₄,h₅⟩)
    houter H hgood hlow

end Game
end
end FiniteRange.Games
