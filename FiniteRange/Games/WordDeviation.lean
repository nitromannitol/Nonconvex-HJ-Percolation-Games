import FiniteRange.Games.WordTail
import FiniteRange.Games.WordUnion

/-! S3: complete sum over all deterministic finite words of ordinary and
exceptional moves. The error bound applies even to a word subsequently
chosen from the random environment. -/

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace FiniteRange.Games

noncomputable section

variable {X A : Type*} [AddCommGroup X] [DecidableEq X] [Fintype A]

def countedWord (v : X) (ex : A → X) (w : List (Option A)) : MoveWord X :=
  w.map (fun a => match a with | none => (true,v) | some a => (false,ex a))

def letterWeight (ordinary exception : ℝ) : Option A → ℝ
  | none => ordinary
  | some _ => exception

theorem word_weight_product (v : X) (ex : A → X) (height : X →+ ℤ)
    (w : List (Option A)) (x : X) (a b : ℝ) :
    (w.map (letterWeight a b)).prod =
      a^(ordinarySites x (countedWord v ex w)).length *
        b^wordExceptions (heightWord height (countedWord v ex w)) := by
  induction w generalizing x with
  | nil => simp [countedWord,ordinarySites,heightWord,wordExceptions]
  | cons i w ih =>
    cases i with
    | none =>
      simp only [countedWord,List.map_cons,letterWeight,List.prod_cons,ordinarySites,
        if_true,List.length_cons,heightWord,wordExceptions,zero_add]
      rw [ih (x+v),pow_succ]
      simp only [countedWord,heightWord]
      ring
    | some i =>
      simp only [countedWord,List.map_cons,letterWeight,List.prod_cons,ordinarySites,
        Bool.false_eq_true,if_false,heightWord,wordExceptions]
      rw [ih (x+ex i),Nat.add_comm 1,pow_succ]
      simp only [countedWord,heightWord]
      ring

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The all-word exponential deviation claim S3, in a generic additive
lattice form with an integer projected height and a separated residue
coloring. The ordinary jump has positive integer height gain, all
exceptional losses are bounded by C, and the bounded centered rewards
are measurable functions of the entire site vectors. -/
theorem all_word_deviation (g : Ω → PayoffField X I J) (distFn : X → X → ℝ)
    {ρ r H : ℝ} (hr : ρ<r) (hH : 0<H)
    (hdep : ∀ S T : Set X, SeparatedBy distFn ρ S T →
      Indep (restrictionSigma g S) (restrictionSigma g T) μ)
    (height : X →+ ℤ) {K : ℕ} (hK : 0<K) (hKr : H*r≤K)
    (hmetric : ∀ x y, |((height x-height y:ℤ):ℝ)|≤H*distFn x y)
    (v : X) (ex : A → X) (C : ℕ) (hv : 1≤height v) (hex : ∀ a, -(C:ℤ)≤height (ex a))
    (f : SiteVector I J → ℝ) (hf : Measurable f) (hg : Measurable g)
    (M : ℝ) (hM : ∀ x, ∀ᵐ ω ∂μ, f (g ω x)∈Set.Icc (-M) M)
    {B : ℝ} (hB : 0≤B)
    (hcenter : ∀ᵐ ω ∂μ, ∀ x, |f (g ω x)-∫ ω',f (g ω' x) ∂μ|≤B)
    {η : ℝ} (hη : 0<η) :
    ∃ P C' c : ℝ, 0≤P ∧ 0<C' ∧ 0<c ∧ ∀ x : X, ∀ b≥0,
      μ.real {ω | ∃ w : List (Option A),
        η*(ordinarySites x (countedWord v ex w)).length+
          P*wordExceptions (heightWord height (countedWord v ex w))+b <
          |((ordinarySites x (countedWord v ex w)).map
            (fun y => f (g ω y)-∫ ω',f (g ω' y) ∂μ)).sum|} ≤ C'*Real.exp (-c*b) := by
  classical
  let V : ℝ := ((‖M-(-M)‖₊/2)^2:ℝ≥0)
  have hV : 0≤V := by positivity
  have hK' : (0:ℝ)<K := by exact_mod_cast hK
  let t := min 1 (η/((K:ℝ)*(V+1)))
  have ht : 0<t := lt_min zero_lt_one (by positivity)
  have htV : V*t ≤ η/K := by
    have ht' : t≤η/((K:ℝ)*(V+1)) := min_le_right _ _
    have h := (le_div_iff₀ (by positivity : 0<(K:ℝ)*(V+1))).mp ht'
    apply (le_div_iff₀ hK').mpr
    nlinarith [mul_nonneg hK'.le ht.le]
  let α := t*η/(2*K)
  have hα : 0<α := by positivity
  have hr₀ : Real.exp (-α)<1 := by
    rw [← Real.exp_zero,Real.exp_lt_exp]
    linarith
  let margin := (1-Real.exp (-α))/(Fintype.card A+1)
  have hmargin : 0<margin := by dsimp [margin]; positivity
  obtain ⟨β₀,hβ₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp Real.tendsto_exp_neg_atTop_nhds_zero).2 margin hmargin)
  let β := max β₀ 1
  have hβ : 0<β := zero_lt_one.trans_le (le_max_right _ _)
  have hβexp := hβ₀ β (le_max_left _ _)
  let ro := Real.exp (-α)
  let re := Real.exp (-β)
  let wt : Option A → ℝ := letterWeight ro re
  let totalWeight := ∑ a : Option A, wt a
  have hwt : ∀ a, 0≤wt a := by intro a; cases a <;> dsimp [wt,letterWeight,ro,re] <;> positivity
  have htotal : totalWeight<1 := by
    unfold totalWeight
    rw [Fintype.sum_option]
    simp only [wt,letterWeight,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hβ' : re < (1-ro)/(Fintype.card A+1) := hβexp
    have h := (lt_div_iff₀ (by positivity : (0:ℝ)<Fintype.card A+1)).mp hβ'
    nlinarith [Real.exp_pos (-β)]
  let P := B*C+(K:ℝ)*β/t
  refine ⟨P,2*(K:ℝ)/(1-totalWeight),t/K,by positivity,by positivity,by positivity,?_⟩
  intro x b hb
  let E (n : ℕ) (w : Fin n → Option A) : Set Ω :=
    {ω | η*(ordinarySites x (countedWord v ex (List.ofFn w))).length+
          P*wordExceptions (heightWord height (countedWord v ex (List.ofFn w)))+b <
          |((ordinarySites x (countedWord v ex (List.ofFn w))).map
            (fun y => f (g ω y)-∫ ω',f (g ω' y) ∂μ)).sum|}
  have hE (n : ℕ) (w : Fin n → Option A) :
      μ.real (E n w) ≤ (2*(K:ℝ)*Real.exp (-(t/K)*b))*∏ i, wt (w i) := by
    let W := countedWord v ex (List.ofFn w)
    let k := (ordinarySites x W).length
    let l := wordExceptions (heightWord height W)
    have hstep : ∀ a ∈ W, (a.1=true → 1≤height a.2)∧(a.1=false → -(C:ℤ)≤height a.2) := by
      intro a ha
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      cases u <;> simp [hv,hex]
    have ht' := fixed_word_tail g distFn hr hH hdep height hK hKr hmetric W C hstep x
      f hf hg M hM hB hcenter ht.le (s := η*k+((K:ℝ)*β/t)*l+b)
    have hset : E n w = {ω | (η*k+((K:ℝ)*β/t)*l+b)+B*C*l <
        |((ordinarySites x W).map (fun y => f (g ω y)-∫ ω',f (g ω' y) ∂μ)).sum|} := by
      ext ω
      change (η*k+P*l+b < _) ↔ (η*k+((K:ℝ)*β/t)*l+b+B*C*l < _)
      have he : η*k+P*l+b=η*k+((K:ℝ)*β/t)*l+b+B*C*l := by dsimp [P]; ring
      rw [he]
    rw [hset]
    apply ht'.trans
    have hprod : (∏ i, wt (w i)) = Real.exp (-α*k-β*l) := by
      rw [← List.prod_ofFn,List.ofFn_comp']
      change ((List.ofFn w).map (letterWeight ro re)).prod = _
      rw [word_weight_product v ex height _ x]
      change ro^k*re^l=_
      rw [show ro=Real.exp (-α) from rfl,show re=Real.exp (-β) from rfl,
        ← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
      congr 1
      ring
    rw [hprod, mul_assoc (2*(K:ℝ)),← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hquad : (k:ℝ)*V*t^2/2≤α*k := by
      have hh := mul_le_mul_of_nonneg_right htV (by positivity : 0≤t*k/2)
      calc
        _ = V*t*(t*k/2) := by ring
        _ ≤ _ := hh
        _ = α*k := by dsimp [α]; ring
    have hf₁ : t*((K:ℝ)*β/t*l)/K=β*l := by field_simp
    have hf₂ : t*(η*k)/K=2*α*k := by dsimp [α]; ring
    change -t*((η*k+((K:ℝ)*β/t)*l+b)/K)+k*V*t^2/2≤-(t/K)*b+(-α*k-β*l)
    rw [show -t*((η*k+((K:ℝ)*β/t)*l+b)/K) =
      -(t*(η*k)/K+t*((K:ℝ)*β/t*l)/K+t*b/K) by ring,hf₁,hf₂]
    rw [show t*b/K=(t/K)*b by ring]
    linarith
  have hsum := all_words_union_bound wt hwt htotal
    (C := 2*(K:ℝ)*Real.exp (-(t/K)*b)) (by positivity) E hE
  have he : {ω | ∃ w : List (Option A),
        η*(ordinarySites x (countedWord v ex w)).length+
          P*wordExceptions (heightWord height (countedWord v ex w))+b <
          |((ordinarySites x (countedWord v ex w)).map
            (fun y => f (g ω y)-∫ ω',f (g ω' y) ∂μ)).sum|} ⊆
      ⋃ n, ⋃ w : Fin n → Option A, E n w := by
    rintro ω ⟨w,hw⟩
    refine Set.mem_iUnion.mpr ⟨w.length,Set.mem_iUnion.mpr ⟨w.get,?_⟩⟩
    simpa [E,List.ofFn_get] using hw
  exact (measureReal_mono he (measure_ne_top _ _)).trans (hsum.trans_eq (by ring))

end
end FiniteRange.Games
