import FiniteRange.Games.Assembly.LineCaseContradiction
import FiniteRange.Games.Assembly.LineContactEvent
import FiniteRange.Games.Assembly.LineExcursions
import FiniteRange.Games.Assembly.LineContactIteration

/-! L8 fixed-order case from the actual A_R witness. The same stationary
plan is used for all excursions and the final barrier. Either a left
excursion gives a two-sided radial bound, or the reachable lower sites
are retained and form a controlled invariant region. -/
open Set
namespace FiniteRange.Games
noncomputable section
namespace Game

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- The actual fixed-order contact event produces the case certificate
used in the deterministic exterior contradiction. All constants and
height budgets are deterministic and may be fixed before sampling. -/
theorem fixed_order_contact_case (G : Game ℤ I J) (rule : Rule) (hfixed : rule≠.fair)
    (W : ℤ→ℝ) {D r : ℕ} (hD : 1≤D) (hr : 0<r) {k : ℤ} (hk : 1≤k)
    {R C B C₀ A J₀ M c k₁ : ℝ} (hC : 0≤C) (hB : 0≤B) (hM : 0≤M)
    (hBM : M+|c|≤B) (hC₀ : C≤C₀) (hC₁ : B≤C₀)
    (hC₂ : 2*C*((k:ℝ)+(D:ℝ))+2*B*(k:ℝ)≤C₀) (hk₁ : k₁≤c)
    (hsmall : C*((k:ℝ)+(D:ℝ))+B*((r:ℝ)+2*(k:ℝ))<R)
    (hrR : (r:ℝ)+(k:ℝ)≤R) (hrk : (k:ℝ)+(D:ℝ)≤r) (hA : (A+1)*(r:ℝ)<R)
    (hscale : ∀ l : ℝ, (r:ℝ)/J₀≤l → l≤J₀*(r:ℝ) →
      l+(D:ℝ)*(⌊l/(32*(D:ℝ))⌋₊:ℝ)≤R ∧ (A+1)*l+B*(⌊l/(32*(D:ℝ))⌋₊:ℝ)<R)
    (hJ₀ : 0<J₀)
    (hdist : ∀ x y : ℤ, dist x y=|((y-x:ℤ):ℝ)|)
    (hmove : ∀ x i j, dist (G.next x i j) x≤D) (hpay : ∀ x i j, |G.reward x i j|≤M)
    (hcontact : G.IsLineContact rule D c R 0 (fun x z => k≤z-x)
      (fun x z => C*((z-x:ℤ):ℝ)) W) :
    Nonempty (LineContactCase G rule D A r J₀ C₀ 1 c k₁ k) := by
  have hD0 : 0<(D:ℝ) := by exact_mod_cast (show 0<D by omega)
  have hr0 : 0<(r:ℝ) := by exact_mod_cast hr
  have hk0 : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hC₀' : 0≤C₀ := hC.trans hC₀
  have hd0 (x : ℤ) : dist x 0=|(x:ℝ)| := by rw [hdist,zero_sub,Int.cast_neg,abs_neg]
  have horder (x z : ℤ) (hx : |(x:ℝ)|≤R+D) (hz : |(z:ℝ)|≤R+D) (h : k≤z-x) :=
    hcontact.2.2.1 x z (by simpa [hd0] using hx) (by simpa [hd0] using hz) h
  have hc (x : ℤ) (hx : |(x:ℝ)|≤R) (hW : W x<R) : G.S rule W x≤W x-c :=
    hcontact.2.2.2 x (by simpa [hd0] using hx) hW
  have hright (x : ℤ) (hx : k≤x) (hR : |(x:ℝ)|≤R+D) : W x≤C*(x:ℝ) := by
    have h := horder 0 x (by simp; linarith) hR (by simpa using hx)
    simpa [hcontact.1] using h
  have hstart (x : ℤ) (hx : k≤x) (hx' : x≤k+(D:ℤ)) : W x≤C*((k:ℝ)+(D:ℝ)) := by
    have hx0 : 0≤(x:ℝ) := by exact_mod_cast (show 0≤x by omega)
    have hxR : |(x:ℝ)|≤R+D := by
      rw [abs_of_nonneg hx0]
      have hh : (x:ℝ)≤(k:ℝ)+(D:ℝ) := by exact_mod_cast hx'
      linarith
    have hh := hright x hx hxR
    exact hh.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hx') hC)
  let Next := fun (x y : ℤ) => |(x:ℝ)|≤R ∧ W x<R ∧ G.ControlledSuccessor rule W x y
  have hstep : ∀ x y, Next x y → W y≤W x+B := by
    rintro x y ⟨hx,hW,h⟩
    have h' : ∃ j, y=G.planNext rule W x j := by simpa [ControlledSuccessor,hfixed] using h
    obtain ⟨j,rfl⟩ := h'
    have hh := G.plan_height_step rule hfixed W x j (hc x hx hW)
    linarith [(abs_le.mp (hpay x (G.planAction rule W x j) j)).2,neg_le_abs c]
  have hjump : ∀ x y, Next x y → |y-x|≤(D:ℤ) := by
    rintro x y ⟨_,_,h⟩
    obtain ⟨j,rfl⟩ : ∃ j, y=G.planNext rule W x j := by simpa [ControlledSuccessor,hfixed] using h
    have hh := hmove x (G.planAction rule W x j) j
    change dist (G.planNext rule W x j) x≤D at hh
    rw [dist_comm,hdist] at hh
    exact_mod_cast hh
  have hAnn : ∀ x : ℤ, DiscreteBand (r:ℝ) J₀ 0 (x:ℝ) →
      W x≤(A+1)*|(x:ℝ)| →
      (G.S rule)^[⌊|(x:ℝ)|/(32*(D:ℝ))⌋₊] W x≤W x-c*(⌊|(x:ℝ)|/(32*(D:ℝ))⌋₊:ℝ) := by
    intro x hband hW
    have hlo : (r:ℝ)/J₀≤|(x:ℝ)| := (div_le_iff₀ hJ₀).mpr (by simpa [DiscreteBand,Real.norm_eq_abs,mul_comm] using hband.1)
    have hhi : |(x:ℝ)|≤J₀*(r:ℝ) := by simpa [DiscreteBand,Real.norm_eq_abs] using hband.2
    obtain ⟨hfit,hheight⟩ := hscale _ hlo hhi
    let t := ⌊|(x:ℝ)|/(32*(D:ℝ))⌋₊
    apply G.contact_iterate_plan rule hfixed (R := R) hD0.le hM hB hBM hmove hpay W t x
    · linarith
    intro z hz hzW
    apply hc z _ hzW
    have hh := dist_triangle z x 0
    rw [hd0,hd0] at hh
    linarith
  have hin (x : ℤ) (hx : |(x:ℝ)|≤r) (hW : W x≤(A+1)*(r:ℝ)) : G.S rule W x+k₁≤W x := by
    have hh := hc x (by linarith) (hW.trans_lt hA)
    linarith
  by_cases hex : ∃ x y : ℤ, LineExcursion Next (-(r:ℤ)-k) k (D:ℤ) x y ∧ y≤ -(r:ℤ)-k
  · obtain ⟨x,y,hpath,hy⟩ := hex
    have hrad (z : ℤ) (hz : |(z:ℝ)|≤r) : W z≤C₀*(|(z:ℝ)|+1) := by
      by_cases hzk : k≤z
      · have hh := hright z hzk (by linarith)
        have hz0 : 0≤(z:ℝ) := by exact_mod_cast (show 0≤z by omega)
        rw [abs_of_nonneg hz0]
        nlinarith [mul_le_mul_of_nonneg_right hC₀ hz0]
      · have hz₁ : -(r:ℤ)≤z := by exact_mod_cast (abs_le.mp hz).1
        obtain ⟨y',hy'₁,hy'₂,hp⟩ := line_excursion_first_passage Next (by omega) hz₁ (lt_of_not_ge hzk) hjump hpath hy
        have hheight := line_excursion_height Next W hB hstep (show z-k<k by omega) hp
        have hy'abs : |(y':ℝ)|≤R+D := by
          have hy'0 : y'≤0 := by omega
          rw [abs_of_nonpos (by exact_mod_cast hy'0)]
          have hh : (z:ℝ)-(k:ℝ)-(D:ℝ)≤y' := by exact_mod_cast hy'₁
          linarith [(abs_le.mp hz).1]
        have hO := horder y' z hy'abs (by linarith) (by omega)
        have hlen : ((z-y':ℤ):ℝ)≤(k:ℝ)+(D:ℝ) := by exact_mod_cast (show z-y'≤k+(D:ℤ) by omega)
        have hzlen : ((k-(z-k):ℤ):ℝ)≤2*(k:ℝ)+|(z:ℝ)| := by push_cast; linarith [neg_le_abs (z:ℝ)]
        have hsum : W z≤2*C*((k:ℝ)+(D:ℝ))+B*(2*(k:ℝ)+|(z:ℝ)|) := by
          nlinarith [hstart x hp.1 hp.2.1,mul_le_mul_of_nonneg_left hlen hC,mul_le_mul_of_nonneg_left hzlen hB]
        exact hsum.trans (by nlinarith [mul_le_mul_of_nonneg_right hC₁ (abs_nonneg (z:ℝ))])
    exact ⟨⟨W,univ,true,hcontact.2.1,fun _ _ => mem_univ _,fun z _ => hrad z,
      fun z _ => hAnn z,fun z _ h => by rcases h with ⟨hf,_⟩|h; cases hf; exact hin z h.1 h.2,
      fun _ _ _ _ _ => mem_univ _⟩⟩
  · have hnoexit : ∀ x y, LineExcursion Next (-(r:ℤ)-k) k (D:ℤ) x y → -(r:ℤ)-k<y :=
      fun x y h => lt_of_not_ge (fun hh => hex ⟨x,y,h,hh⟩)
    let S := {z : ℤ | z<k ∧ ∃ x, LineExcursion Next (-(r:ℤ)-k) k (D:ℤ) x z}
    let L := {z : ℤ | k≤z} ∪ S
    obtain ⟨hS,hSnext⟩ := line_retained_region Next W hB hC hstep (r := (r:ℤ)) (k := k) (D := (D:ℤ))
      (by positivity) (by omega) (fun x hx hx' => by push_cast; exact hstart x hx hx') hnoexit
    have hSelig (z : ℤ) (hz : z∈S) : |(z:ℝ)|≤R ∧ W z<R := by
      obtain ⟨hlo,hhi⟩ := hS z hz
      have hlo' : -(r:ℝ)-(k:ℝ)≤z := by exact_mod_cast hlo.le
      have hz' : (z:ℝ)<k := by exact_mod_cast hz.1
      have hbound : |(z:ℝ)|≤R := abs_le.mpr ⟨by linarith,by linarith⟩
      push_cast at hhi
      exact ⟨hbound,hhi.trans_lt hsmall⟩
    have hLelig (x : ℤ) (hx : x∈L) (hh : (false=false ∧ x<k) ∨ (|(x:ℝ)|≤r ∧ W x≤(A+1)*(r:ℝ))) :
        |(x:ℝ)|≤R ∧ W x<R := by
      rcases hh with h |⟨h₁,h₂⟩
      · exact hSelig x (by rcases hx with hx |hx; exact (not_lt_of_ge hx h.2).elim; exact hx)
      · exact ⟨by linarith,h₂.trans_lt hA⟩
    refine ⟨⟨W,L,false,hcontact.2.1,?_ ,?_ ,?_ ,?_ ,?_⟩⟩
    · intro z h
      exact Or.inl (by simpa using h)
    · intro z h hz
      have hzk : k≤z := by simpa using h
      have hh := hright z hzk (by linarith)
      have hz0 : 0≤(z:ℝ) := by exact_mod_cast (show 0≤z by omega)
      rw [abs_of_nonneg hz0]
      nlinarith [mul_le_mul_of_nonneg_right hC₀ hz0]
    · exact fun z _ => hAnn z
    · intro z hz hh
      obtain ⟨h₁,h₂⟩ := hLelig z hz hh
      have h := hc z h₁ h₂
      linarith
    intro x hx hh y hy
    obtain ⟨h₁,h₂⟩ := hLelig x hx hh
    have hxy : Next x y := ⟨h₁,h₂,hy⟩
    rcases hx with hx |hx
    · by_cases hyk : k≤y
      · exact Or.inl hyk
      · have hxd : x≤k+(D:ℤ) := by have h := (abs_le.mp (hjump x y hxy)).1; omega
        have he : LineExcursion Next (-(r:ℤ)-k) k (D:ℤ) x y := by
          let v := fun i : ℕ => if i=0 then x else y
          refine ⟨hx,hxd,1,by omega,v,by simp [v],by simp [v],?_ ,?_⟩
          · intro i hi
            have e : i=0 := by omega
            subst i
            simpa [v] using hxy
          intro i hi hi'
          omega
        exact Or.inr ⟨lt_of_not_ge hyk,x,he⟩
    · rcases hSnext x hx y hxy with h|h
      · exact Or.inr h
      · exact Or.inl h

end Game
end
end FiniteRange.Games
