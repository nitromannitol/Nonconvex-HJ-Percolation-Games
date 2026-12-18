import FiniteRange.Games.TimedPolicy
import FiniteRange.Games.LayerConditioning
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Bernoulli

/-! L7: the actual public-fair-coin path law, with conditioning only
on the revealed coins. The policy decides from the full observed
history, including both actions and the announcement order. -/

open MeasureTheory ProbabilityTheory

namespace FiniteRange.Games

noncomputable section

abbrev CoinPath := ℕ → Bool

def fairCoin : Measure Bool := bernoulliMeasure true false ⟨1/2,by norm_num,by norm_num⟩

instance fairCoin_probability : IsProbabilityMeasure fairCoin := by unfold fairCoin; infer_instance

def fairCoinLaw : Measure CoinPath := Measure.infinitePi (fun _ : ℕ => fairCoin)

instance fairCoinLaw_probability : IsProbabilityMeasure fairCoinLaw := by unfold fairCoinLaw; infer_instance

def coinPrefix (n : ℕ) (ω : CoinPath) : Fin n → Bool := fun i => ω i

@[reducible] def coinPast (n : ℕ) : MeasurableSpace CoinPath := MeasurableSpace.comap (coinPrefix n) inferInstance

theorem coinPrefix_measurable (n : ℕ) : Measurable (coinPrefix n) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (i:ℕ)

theorem coinPast_le (n : ℕ) : coinPast n ≤ (inferInstance : MeasurableSpace CoinPath) := (coinPrefix_measurable n).comap_le

theorem coinPast_mono : Monotone coinPast := by
  intro n m hnm
  let F : (Fin m→Bool) → (Fin n→Bool) := fun w i => w ⟨i,i.isLt.trans_le hnm⟩
  have hm : Measurable F := measurable_pi_iff.mpr fun i => measurable_pi_apply _
  exact (hm.comp (comap_measurable (coinPrefix m))).comap_le

theorem coinPrefix_next_independent (n : ℕ) : IndepFun (coinPrefix n) (fun ω : CoinPath => ω n) fairCoinLaw := by
  let S := Finset.range n
  let T := ({n}:Finset ℕ)
  have hi : iIndepFun (fun i (ω : CoinPath) => ω i) fairCoinLaw :=
    iIndepFun_infinitePi (P := fun _ : ℕ => fairCoin) (X := fun _ => id) (fun _ => measurable_id)
  have hind := hi.indepFun_finset S T (by simp [S,T]) (fun i => measurable_pi_apply i)
  let F : (↥S→Bool) → (Fin n→Bool) := fun w i => w ⟨i,Finset.mem_range.mpr i.isLt⟩
  let H : (↥T→Bool) → Bool := fun w => w ⟨n,by simp [T]⟩
  have hF : Measurable F := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hH : Measurable H := measurable_pi_apply _
  exact hind.comp hF hH

theorem fairCoinLaw_map_eval (n : ℕ) : Measure.map (fun ω : CoinPath => ω n) fairCoinLaw=fairCoin :=
  Measure.infinitePi_map_eval (fun _ : ℕ => fairCoin) n

/-- The conditional mean of any real measurable bounded function of the
first n coins and the next coin is the mean of its two possible values. -/
theorem fair_coin_conditional_mean (n : ℕ) (f : (Fin n→Bool)×Bool → ℝ)
    (hf : Measurable f) {M : ℝ} (hM : 0≤M) (hb : ∀ z, |f z|≤M) :
    fairCoinLaw[fun ω => f (coinPrefix n ω,ω n) | coinPast n] =ᵐ[fairCoinLaw]
      fun ω => (f (coinPrefix n ω,true)+f (coinPrefix n ω,false))/2 := by
  have h := condExp_independent_pair (coinPrefix n) (fun ω : CoinPath => ω n) (coinPrefix_measurable n)
    (measurable_pi_apply n) (coinPrefix_next_independent n) f hf hM hb
  rw [fairCoinLaw_map_eval] at h
  filter_upwards [h] with ω hω
  change (fairCoinLaw[fun ω => f (coinPrefix n ω,ω n) | coinPast n]) ω=_ at hω
  rw [hω]
  unfold fairCoin
  rw [integral_bernoulliMeasure]
  norm_num <;> ring

variable {I J X : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def policyTurn (max : MaxPolicy I J) (min : MinPolicy I J) (h : History I J) (c : Bool) : ObservedTurn I J :=
  if c then (true,max.first h,min.answer h (max.first h)) else
    (false,max.answer h (min.first h),min.first h)

def playHistory (max : MaxPolicy I J) (min : MinPolicy I J) : (n : ℕ) → (Fin n → Bool) → History I J
  | 0,_ => []
  | n+1,ω =>
    let h := playHistory max min n (fun i => ω i.castSucc)
    h++[policyTurn max min h (ω (Fin.last n))]

theorem playHistory_length (max : MaxPolicy I J) (min : MinPolicy I J) (n : ℕ) (ω : Fin n→Bool) :
    (playHistory max min n ω).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [playHistory,ih]

namespace Game

variable (G : Game X I J)

def playSite (max : MaxPolicy I J) (min : MinPolicy I J) (origin : X) (n : ℕ) (ω : CoinPath) : X :=
  G.historySite origin (playHistory max min n (coinPrefix n ω))

def playReward (max : MaxPolicy I J) (min : MinPolicy I J) (origin : X) (n : ℕ) (ω : CoinPath) : ℝ :=
  let h := playHistory max min n (coinPrefix n ω)
  let t := policyTurn max min h (ω n)
  G.reward (G.historySite origin h) t.2.1 t.2.2

theorem playSite_succ (max : MaxPolicy I J) (min : MinPolicy I J) (origin : X) (n : ℕ) (ω : CoinPath) :
    G.playSite max min origin (n+1) ω=
      let t := policyTurn max min (playHistory max min n (coinPrefix n ω)) (ω n)
      G.next (G.playSite max min origin n ω) t.2.1 t.2.2 := by
  simp [playSite,historySite,playHistory,coinPrefix,List.foldl_append]
  rfl

theorem playSite_distance [PseudoMetricSpace X] (max : MaxPolicy I J) (min : MinPolicy I J)
    (origin : X) {D : ℝ} (hD : ∀ x i j, dist (G.next x i j) x≤D) (n : ℕ) (ω : CoinPath) :
    dist (G.playSite max min origin n ω) origin≤D*n := by
  induction n with
  | zero => simp [playSite,playHistory,historySite]
  | succ n ih =>
    rw [playSite_succ]
    dsimp only
    let t := policyTurn max min (playHistory max min n (coinPrefix n ω)) (ω n)
    have h := dist_triangle (G.next (G.playSite max min origin n ω) t.2.1 t.2.2)
      (G.playSite max min origin n ω) origin
    have h' := hD (G.playSite max min origin n ω) t.2.1 t.2.2
    change dist (G.next (G.playSite max min origin n ω) t.2.1 t.2.2) origin≤_
    push_cast
    linarith only [h,h',ih]

def playTotal (max : MaxPolicy I J) (min : MinPolicy I J) (origin : X) (n : ℕ) (ω : CoinPath) : ℝ :=
  ∑ k∈Finset.range n, G.playReward max min origin k ω

def playPotentialStep (max : MaxPolicy I J) (min : MinPolicy I J) (origin : X)
    (F : ℕ → X → ℝ) (n : ℕ) (z : (Fin n→Bool)×Bool) : ℝ :=
  let h := playHistory max min n z.1
  let x := G.historySite origin h
  let t := policyTurn max min h z.2
  G.reward x t.2.1 t.2.2+F (n+1) (G.next x t.2.1 t.2.2)

theorem playPotentialStep_eq (max : MaxPolicy I J) (min : MinPolicy I J) (origin : X) (F : ℕ → X → ℝ)
    (n : ℕ) (ω : CoinPath) :
    G.playPotentialStep max min origin F n (coinPrefix n ω,ω n)=
      G.playReward max min origin n ω+F (n+1) (G.playSite max min origin (n+1) ω) := by
  rw [playSite_succ]
  rfl

end Game
end
end FiniteRange.Games
