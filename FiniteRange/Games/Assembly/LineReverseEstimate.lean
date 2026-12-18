import FiniteRange.Games.Comparison
import FiniteRange.Games.Affine

/-! L8. A nonzero mean displacement reverses the one-sided horizon
comparison. An affine Bellman barrier gives the exact overshoot bound
without needing an additional stopped-policy formalization. -/
namespace FiniteRange.Games
noncomputable section
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem lattice_line_reverse_pos (q : I→J→ℤ) (g : ℤ→I→J→ℝ) (rule : Rule)
    {M C D : ℝ} (hM : 0≤M) (hC : 0≤C) (hD : 0≤D)
    (hpay : ∀ x i j, |g x i j|≤M) (hmove : ∀ i j, |(q i j:ℝ)|≤D)
    {k : ℤ} (hk : 1≤k) (hs : 0<matrixValue rule (fun i j => (q i j:ℝ)))
    (horder : ∀ n x z, k≤z-x → (latticeGame q g).total rule n x-
      (latticeGame q g).total rule n z≤C*((z-x:ℤ):ℝ)) :
    ∀ n x z, k≤z-x → (latticeGame q g).total rule n z-(latticeGame q g).total rule n x≤
      2*M/matrixValue rule (fun i j => (q i j:ℝ))*(((z-x:ℤ):ℝ)+k+D)+C*(k+D) := by
  let G := latticeGame q g
  let σ := matrixValue rule (fun i j => (q i j:ℝ))
  let A := 2*M/σ
  have hA : 0≤A := by dsimp [A,σ]; positivity
  have hAσ : A*σ=2*M := div_mul_cancel₀ _ hs.ne'
  have hk' : 0≤(k:ℝ) := by exact_mod_cast (show 0≤k by omega)
  intro n x z hx
  let B := fun y : ℤ => A*((z:ℝ)+k+D-(y:ℝ))+C*((k:ℝ)+D)
  have hB (y : ℤ) (hy : (y:ℝ)≤(z:ℝ)+k+D) : 0≤B y := by
    dsimp [B]
    exact add_nonneg (mul_nonneg hA (by linarith only [hy])) (mul_nonneg hC (add_nonneg hk' hD))
  have hbound (n : ℕ) (y : ℤ) (hy : (y:ℝ)≤(z:ℝ)+k+D) :
      G.total rule n y≥G.total rule n z-B y := by
    induction n generalizing y with
    | zero =>
      change (0:ℝ)≥0-B y
      linarith only [hB y hy]
    | succ n ih =>
      by_cases hhit : z+k≤y
      · have hh := horder (n+1) z y (by omega)
        have hdiff : ((y-z:ℤ):ℝ)≤(k:ℝ)+D := by push_cast; linarith only [hy]
        have hC' := mul_le_mul_of_nonneg_left hdiff hC
        dsimp [B]
        linarith only [hh,hC',mul_nonneg hA (show 0≤(z:ℝ)+k+D-(y:ℝ) by linarith only [hy])]
      have hle : (y:ℝ)≤(z:ℝ)+k := by exact_mod_cast (show y≤z+k by omega)
      have hsucc (i : I) (j : J) : ((y+q i j:ℤ):ℝ)≤(z:ℝ)+k+D := by
        push_cast
        linarith only [hle,(abs_le.mp (hmove i j)).2]
      have hstep : G.total rule (n+1) y≥G.total rule n z-B y-M+A*σ := by
        change matrixValue rule (fun i j => 1*g y i j+1*G.total rule n (y+q i j))≥_
        unfold σ
        rw [add_comm (G.total rule n z-B y-M),← matrixValue_affine rule A (G.total rule n z-B y-M) hA (fun i j => (q i j:ℝ))]
        apply matrixValue_mono
        intro i j
        have hh := ih (y+q i j) (hsucc i j)
        have he : B (y+q i j)=B y-A*(q i j:ℝ) := by dsimp [B]; push_cast; ring
        rw [he] at hh
        linarith only [hh,(abs_le.mp (hpay y i j)).1]
      have hage := G.total_age_bound rule hpay n 1 z
      rw [Nat.cast_one,mul_one] at hage
      linarith only [hstep,(abs_le.mp hage).2,hAσ]
  have hx' : (x:ℝ)≤(z:ℝ)+k+D := by
    have hh : (k:ℝ)≤((z-x:ℤ):ℝ) := by exact_mod_cast hx
    push_cast at hh
    linarith only [hh,hk',hD]
  have hh := hbound n x hx'
  dsimp [B,A,σ] at hh
  push_cast
  linarith only [hh]

theorem lattice_reverse_coordinate_total (q : I→J→ℤ) (g : ℤ→I→J→ℝ)
    (rule : Rule) (n : ℕ) (x : ℤ) :
    (latticeGame (fun j i => -q i j) (fun y j i => -g (-y) i j)).total rule.reflect n x=
      -(latticeGame q g).total rule n (-x) := by
  induction n generalizing x with
  | zero => simp [Game.total]
  | succ n ih =>
    change matrixValue rule.reflect (fun j i => 1*(-g (-x) i j)+1*
      (latticeGame (fun j i => -q i j) (fun y j i => -g (-y) i j)).total rule.reflect n (x+ -q i j))=
      -matrixValue rule (fun i j => 1*g (-x) i j+1*(latticeGame q g).total rule n (-x+q i j))
    simp only [one_mul,ih,show ∀ i j, -(x+ -q i j)= -x+q i j by intro i j; ring,← neg_add]
    exact matrixValue_reflect rule (fun i j => g (-x) i j+(latticeGame q g).total rule n (-x+q i j))

theorem lattice_line_reverse_nonzero (q : I→J→ℤ) (g : ℤ→I→J→ℝ) (rule : Rule)
    {M C D : ℝ} (hM : 0≤M) (hC : 0≤C) (hD : 0≤D)
    (hpay : ∀ x i j, |g x i j|≤M) (hmove : ∀ i j, |(q i j:ℝ)|≤D)
    {k : ℤ} (hk : 1≤k) (hs : matrixValue rule (fun i j => (q i j:ℝ))≠0)
    (horder : ∀ n x z, k≤z-x → (latticeGame q g).total rule n x-
      (latticeGame q g).total rule n z≤C*((z-x:ℤ):ℝ)) :
    ∀ n x z, k≤z-x → (latticeGame q g).total rule n z-(latticeGame q g).total rule n x≤
      2*M/|matrixValue rule (fun i j => (q i j:ℝ))| *(((z-x:ℤ):ℝ)+k+D)+C*(k+D) := by
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · let qr := fun j i => -q i j
    let gr := fun x j i => -g (-x) i j
    have he : matrixValue rule.reflect (fun j i => (qr j i:ℝ))=
        -matrixValue rule (fun i j => (q i j:ℝ)) := by
      unfold qr
      push_cast
      exact matrixValue_reflect rule _
    have hsr : 0<matrixValue rule.reflect (fun j i => (qr j i:ℝ)) := by rw [he]; linarith
    have hpay' : ∀ x j i, |gr x j i|≤M := by intro x j i; simpa only [gr,abs_neg] using hpay (-x) i j
    have hmove' : ∀ j i, |(qr j i:ℝ)|≤D := by intro j i; simpa only [qr,Int.cast_neg,abs_neg] using hmove i j
    have hord : ∀ n x z, k≤z-x → (latticeGame qr gr).total rule.reflect n x-
        (latticeGame qr gr).total rule.reflect n z≤C*((z-x:ℤ):ℝ) := by
      intro n x z hxz
      have hh := horder n (-z) (-x) (by omega)
      have he' : -x - -z=z-x := by ring
      rw [he'] at hh
      dsimp [qr,gr]
      rw [lattice_reverse_coordinate_total,lattice_reverse_coordinate_total]
      linarith only [hh]
    intro n x z hx
    have hh := lattice_line_reverse_pos qr gr rule.reflect hM hC hD hpay' hmove' hk hsr hord n (-z) (-x) (by omega)
    rw [he,show -x - -z=z-x by ring] at hh
    dsimp [qr,gr] at hh
    rw [lattice_reverse_coordinate_total,lattice_reverse_coordinate_total,neg_neg,neg_neg] at hh
    rw [abs_of_neg hneg]
    linarith only [hh]
  · simpa only [abs_of_pos hpos] using lattice_line_reverse_pos q g rule hM hC hD hpay hmove hk hpos horder

/-- At long distances the overshoot bound is again linear, and once both
long-distance estimates hold the same comparison at nearby sites follows
by comparison through the site k units beyond the larger. -/
theorem line_two_sided_nearby (f : ℤ→ℝ) {C : ℝ} (hC : 0≤C) {k : ℤ} (hk : 1≤k)
    (hfar : ∀ x z, k≤z-x → |f z-f x|≤C*((z-x:ℤ):ℝ)) :
    ∀ x z, |f z-f x|≤C*(1+2*(k:ℝ))*|((z-x:ℤ):ℝ)| := by
  have hk' : 1≤(k:ℝ) := by exact_mod_cast hk
  have hf (x z : ℤ) (hxz : x≤z) :
      |f z-f x|≤C*(1+2*(k:ℝ))*|((z-x:ℤ):ℝ)| := by
    by_cases he : x=z
    · simp [he]
    have hgap : 1≤((z-x:ℤ):ℝ) := by exact_mod_cast (show 1≤z-x by omega)
    have h₁ := hfar x (z+k) (by omega)
    have h₂ := hfar z (z+k) (by omega)
    have htri := abs_sub_le (f z) (f (z+k)) (f x)
    rw [abs_sub_comm (f z) (f (z+k))] at htri
    have h₃ : ((z+k-x:ℤ):ℝ)=((z-x:ℤ):ℝ)+(k:ℝ) := by push_cast; ring
    have h₄ : ((z+k-z:ℤ):ℝ)=(k:ℝ) := by push_cast; ring
    rw [h₃] at h₁
    rw [h₄] at h₂
    rw [abs_of_nonneg (zero_le_one.trans hgap)]
    have h₅ := mul_le_mul_of_nonneg_left hgap (show 0≤2*C*(k:ℝ) by positivity)
    nlinarith only [h₁,h₂,htri,h₅]
  intro x z
  rcases le_total x z with h|h
  · exact hf x z h
  · have hh := hf z x h
    rw [abs_sub_comm (f x) (f z),show (x-z:ℤ)= -(z-x) by ring,Int.cast_neg,abs_neg] at hh
    exact hh

theorem lattice_line_two_sided_nonzero (q : I→J→ℤ) (g : ℤ→I→J→ℝ) (rule : Rule)
    {M C D : ℝ} (hM : 0≤M) (hC : 0≤C) (hD : 0≤D)
    (hpay : ∀ x i j, |g x i j|≤M) (hmove : ∀ i j, |(q i j:ℝ)|≤D)
    {k : ℤ} (hk : 1≤k) (hs : matrixValue rule (fun i j => (q i j:ℝ))≠0)
    (horder : ∀ n x z, k≤z-x → (latticeGame q g).total rule n x-
      (latticeGame q g).total rule n z≤C*((z-x:ℤ):ℝ)) :
    ∃ C'≥(0:ℝ), ∀ n x z, |(latticeGame q g).total rule n x-(latticeGame q g).total rule n z|≤
      C'*|((z-x:ℤ):ℝ)| := by
  let A := 2*M/|matrixValue rule (fun i j => (q i j:ℝ))|
  let B := max C (A*(1+(k:ℝ)+D)+C*((k:ℝ)+D))
  have hA : 0≤A := by dsimp [A]; positivity
  have hB : 0≤B := hC.trans (le_max_left _ _)
  have hk' : 1≤(k:ℝ) := by exact_mod_cast hk
  refine ⟨B*(1+2*(k:ℝ)),by positivity,fun n x z => ?_⟩
  rw [abs_sub_comm]
  apply line_two_sided_nearby ((latticeGame q g).total rule n) hB hk _
  intro y w hyw
  have hh := lattice_line_reverse_nonzero q g rule hM hC hD hpay hmove hk hs horder n y w hyw
  have hgap : 1≤((w-y:ℤ):ℝ) := by exact_mod_cast (show 1≤w-y by omega)
  have h₁ := mul_le_mul_of_nonneg_right (le_max_left C (A*(1+(k:ℝ)+D)+C*((k:ℝ)+D)))
    (zero_le_one.trans hgap)
  have h₂ := mul_le_mul_of_nonneg_right (le_max_right C (A*(1+(k:ℝ)+D)+C*((k:ℝ)+D)))
    (zero_le_one.trans hgap)
  have h₃ := mul_le_mul_of_nonneg_left hgap (show 0≤A*((k:ℝ)+D)+C*((k:ℝ)+D) by positivity)
  exact abs_le.mpr ⟨by linarith only [horder n y w hyw,h₁],by dsimp [B,A] at h₂ h₃ ⊢; linarith only [hh,h₂,h₃]⟩

end
end FiniteRange.Games
