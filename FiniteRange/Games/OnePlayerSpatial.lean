import FiniteRange.Games.OnePlayerGroup

/-! O2: travelling repeatedly along one allowed displacement gives the
one-sided spatial comparison used in the induction over the generator
coordinates. Nonnegative payments ensure the travel can be prepended. -/

namespace FiniteRange.Games

noncomputable section

variable {X A : Type*} [AddCommGroup X] [Fintype A] [Nonempty A]

theorem onePlayer_forward_total (q : A → X) (g : X → A → ℝ) (rule : Rule)
    (hg : ∀ x i, 0≤g x i) (i : A) (n m : ℕ) (x : X) :
    (singlePlayerGame q g).total rule n (x+m • q i)≤(singlePlayerGame q g).total rule (n+m) x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have h := ih (x+q i)
    rw [show x+q i+m • q i=x+(m+1) • q i by rw [succ_nsmul]; abel] at h
    apply h.trans
    change (singlePlayerGame q g).total rule (n+m) (x+q i) ≤
      (singlePlayerGame q g).T rule ((singlePlayerGame q g).total rule (n+m)) x
    rw [singlePlayer_T]
    exact (le_add_of_nonneg_left (hg x i)).trans (le_finiteMax (fun i => g x i+(singlePlayerGame q g).total rule (n+m) (x+q i)) i)

theorem onePlayer_forward_bound (q : A → X) (g : X → A → ℝ) (rule : Rule)
    {B : ℝ} (hb : ∀ x i, 0≤g x i∧g x i≤B) (i : A) (n m : ℕ) (x : X) :
    (singlePlayerGame q g).total rule n (x+m • q i)-(singlePlayerGame q g).total rule n x≤B*m := by
  have h := onePlayer_forward_total q g rule (fun x i => (hb x i).1) i n m x
  have h' := (singlePlayerGame q g).total_age_bound rule
    (fun x i j => show |g x i|≤B from by rw [abs_of_nonneg (hb x i).1]; exact (hb x i).2) n m x
  linarith [(abs_le.mp h').2]

theorem onePlayer_forward_average (q : A → X) (g : X → A → ℝ) (rule : Rule)
    {B : ℝ} (hb : ∀ x i, 0≤g x i∧g x i≤B) (i : A) {n : ℕ} (hn : 0<n)
    (m : ℕ) (x : X) :
    (singlePlayerGame q g).average rule n (x+m • q i)-(singlePlayerGame q g).average rule n x≤B*m/n := by
  unfold Game.average
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (onePlayer_forward_bound q g rule hb i n m x) (Nat.cast_nonneg _)

/-- An unmarked lower and upper index close to a tested index squeeze the
horizon average at the latter. The index interval may be anywhere on
the generator line and the other generator coordinates remain fixed. -/
theorem onePlayer_nearby_mark_squeeze (q : A → X) (g : X → A → ℝ) (rule : Rule)
    {B : ℝ} (hb : ∀ x i, 0≤g x i∧g x i≤B) (i : A) {n : ℕ} (hn : 0<n)
    (x : X) (l j r : ℤ) (hl : l≤j) (hr : j≤r) (v ε : ℝ)
    (hδ₁ : ((j-l:ℤ):ℝ)≤ε*n) (hδ₂ : ((r-j:ℤ):ℝ)≤ε*n)
    (hlo : |(singlePlayerGame q g).average rule n (x+l • q i)-v|≤ε)
    (hhi : |(singlePlayerGame q g).average rule n (x+r • q i)-v|≤ε) :
    |(singlePlayerGame q g).average rule n (x+j • q i)-v|≤(1+B)*ε := by
  let a := (j-l).toNat
  let b := (r-j).toNat
  have ha : (a:ℤ)=j-l := Int.toNat_of_nonneg (sub_nonneg.mpr hl)
  have hb' : (b:ℤ)=r-j := Int.toNat_of_nonneg (sub_nonneg.mpr hr)
  have h₁ := onePlayer_forward_average q g rule hb i hn a (x+l • q i)
  have h₂ := onePlayer_forward_average q g rule hb i hn b (x+j • q i)
  have he₁ : x+l • q i+a • q i=x+j • q i := by
    rw [← natCast_zsmul,ha,add_assoc,← add_zsmul]
    congr 2
    omega
  have he₂ : x+j • q i+b • q i=x+r • q i := by
    rw [← natCast_zsmul,hb',add_assoc,← add_zsmul]
    congr 2
    omega
  rw [he₁] at h₁
  rw [he₂] at h₂
  have hB : 0≤B := (hb x i).1.trans (hb x i).2
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hε₁ : B*a/n≤B*ε := by
    apply (div_le_iff₀ hn').mpr
    have ha' : (a:ℝ)≤ε*n := by
      rw [← ha] at hδ₁; exact_mod_cast hδ₁
    nlinarith [mul_le_mul_of_nonneg_left ha' hB]
  have hε₂ : B*b/n≤B*ε := by
    apply (div_le_iff₀ hn').mpr
    have hb'' : (b:ℝ)≤ε*n := by
      rw [← hb'] at hδ₂; exact_mod_cast hδ₂
    nlinarith [mul_le_mul_of_nonneg_left hb'' hB]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hhi).1],by linarith [(abs_le.mp hlo).2]⟩

end
end FiniteRange.Games
