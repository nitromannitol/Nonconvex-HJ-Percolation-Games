import FiniteRange.Games.StoppedVisit

/-! S2: the strict symbol sign obstruction. A strategy with integrable
visit time cannot force a displacement of negative projected height when
Max can maintain a nonnegative expected height increment. -/

namespace FiniteRange.Games

noncomputable section

theorem no_summable_harmonic_lower {s : ℕ→ℝ} (hs : Summable s) {a B : ℝ}
    (ha : 0<a) (hB : 0≤B) (hnon : ∀ n, 0≤s n)
    (h : ∀ n, a≤(B*n+a)*s n) : False := by
  let c := a/(B+a)
  have hc : 0<c := by positivity
  have hsum : Summable (fun n : ℕ => c/(n:ℝ)) := by
    apply Summable.of_norm_bounded_eventually_nat hs
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn' : (1:ℝ)≤n := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (by positivity)]
    apply (div_le_iff₀ (by linarith : (0:ℝ)<n)).mpr
    have h₁ : B*n+a≤(B+a)*n := by nlinarith
    have h₂ := (h n).trans (mul_le_mul_of_nonneg_right h₁ (hnon n))
    dsimp [c]
    apply (div_le_iff₀ (by positivity : 0<B+a)).mpr
    nlinarith
  have ht := hsum.mul_left (1/c)
  have hn : Summable (fun n : ℕ => 1/(n:ℝ)) := by
    have he (n : ℕ) : (1/c)*(c/(n:ℝ))=1/(n:ℝ) := by
      by_cases h : (n:ℝ)=0
      · simp [h]
      · field_simp
    exact ht.congr he
  exact Real.not_summable_one_div_natCast hn

variable {X I J : Type*} [AddCommGroup X] [DecidableEq X]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- For projected displacement payments, Max chooses the same max-first
row or best-response row at every nonabsorbed site. -/
def driftMaxPolicy (q : I → J → X) (p : X →+ ℝ) : MaxPolicy I J :=
  ⟨fun _ => argmax (fun i => finiteMin (fun j => p (q i j))),
    fun _ j => argmax (fun i => p (q i j))⟩

theorem driftMaxPolicy_after (q : I → J → X) (p : X →+ ℝ) (turn : ObservedTurn I J) :
    (driftMaxPolicy q p).after turn = driftMaxPolicy q p := rfl

theorem driftMax_terminal (q : I → J → X) (g : X→I→J→ℝ) (p : X→+ℝ)
    (rule : Rule) (hσ : 0≤matrixValue rule (fun i j => p (q i j)))
    (target : X) (n : ℕ) (min : MinPolicy I J) (x : X) :
    p x ≤ ((latticeGame q g).visitGame target).terminalExpectation rule p n
      (driftMaxPolicy q p) min x := by
  induction n generalizing x min with
  | zero => rfl
  | succ n ih =>
    by_cases hx : x=target
    · subst x
      rw [Game.terminalExpectation_at_target]
    let H := (latticeGame q g).visitGame target
    let a := fun i j => p (q i j)
    let i₁ := argmax (fun i => finiteMin (a i))
    let j₂ := min.first []
    let i₂ := argmax (fun i => a i j₂)
    have h₁ : maxFirstValue a ≤ a i₁ (min.answer [] i₁) :=
      finiteMin_le (a i₁) (min.answer [] i₁)
    have h₂ : minFirstValue a ≤ a i₂ j₂ :=
      finiteMin_le (fun j => finiteMax (fun i => a i j)) j₂
    have hbranch (r : Bool) (i : I) (j : J) :
        p x+a i j ≤ H.terminalExpectation rule p n (driftMaxPolicy q p)
          (min.after (r,i,j)) (x+q i j) := by
      rw [← map_add]
      exact ih _ _
    have hh₁ := hbranch true i₁ (min.answer [] i₁)
    have hh₂ := hbranch false i₂ j₂
    change 0≤matrixValue rule a at hσ
    have hn (i : I) (j : J) : H.next x i j = x+q i j := by
      simp [H,Game.visitGame,hx,latticeGame]
    have hf : (driftMaxPolicy q p).first [] = i₁ := rfl
    have ha : (driftMaxPolicy q p).answer [] j₂ = i₂ := rfl
    change p x ≤ H.terminalExpectation rule p (n+1) (driftMaxPolicy q p) min x
    cases rule <;> simp only [matrixValue] at hσ <;>
      simp only [Game.terminalExpectation,hf,← show j₂ = min.first [] from rfl,ha,hn,
        driftMaxPolicy_after] <;> linarith

/-- Strict sign of the projected symbol under a forceable exact visit in
the negative direction. It includes fair public chance and arbitrary
history-dependent visiting strategies. -/
theorem min_visit_symbol_negative (q : I → J → X) (g : X→I→J→ℝ) (p : X→+ℝ)
    (rule : Rule) {B C : ℝ} (hB : 0≤B) (hjump : ∀ i j, |p (q i j)|≤B)
    (x y : X) (hneg : p y<p x) (hvisit : (latticeGame q g).ForcesMinVisit rule x y C) :
    matrixValue rule (fun i j => p (q i j)) < 0 := by
  by_contra! hsym
  obtain ⟨min,hmin⟩ := Game.ForcesMinVisit.summable_survival (latticeGame q g) rule x y C hvisit
  let max := driftMaxPolicy q p
  let G := latticeGame q g
  let s := fun n => G.survivalProb rule y n max min x
  apply no_summable_harmonic_lower (hmin max) (a := p x-p y)
    (sub_pos.mpr hneg) hB (fun n => G.survivalProb_nonneg rule y n max min x)
  intro n
  have hdrift := driftMax_terminal q g p rule hsym y n min x
  have hdiff := G.terminalExpectation_target_bound rule y p hB
    (fun z i j => by
      change |p (z+q i j)-p z|≤B
      rw [map_add,add_sub_cancel_left]
      exact hjump i j) n max min x
  rw [abs_of_pos (sub_pos.mpr hneg)] at hdiff
  change p x-p y≤(B*n+(p x-p y))*s n
  exact (sub_le_sub_right hdrift _).trans ((le_abs_self _).trans hdiff)

end
end FiniteRange.Games
