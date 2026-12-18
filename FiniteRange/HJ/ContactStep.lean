import FiniteRange.HJ.Contact

noncomputable section

namespace FiniteRange.HJ

variable {d : ℕ}

/-- D7's excess over a plane moving at rate `c`. -/
def planeExcess (S : Evolution d) (p : Space d) (c : ℝ)
    (x : Space d) (s : ℝ) : ℝ :=
  plane p x - S s (plane p) x - c * s

/-- D7, the short-time contact construction. The assumptions are the
space/time Lipschitz bounds on plane evolution from (F1), constant addition
and the semigroup from (F2), and local order from (F3). -/
theorem contact_witness {S : Evolution d} {T M η C L A c : ℝ} (p : Space d)
    (hT : 0 < T) (hη : 0 < η) (hM : 1 ≤ M)
    (hC : 1 ≤ C) (hL : 0 ≤ L) (_hA : 0 ≤ A)
    (hCL : ‖p‖ + L ≤ C) (hCA : A + |c| ≤ C)
    (hspace : ∀ s ≥ 0, SpatialLipschitz L (S s (plane p)))
    (htime : ∀ x s t, 0 ≤ s → 0 ≤ t →
      |S s (plane p) x - S t (plane p) x| ≤ A * |s - t|)
    (hsemi : IsEvolutionSemigroup S) (hadd : AddsConstants S)
    (hloc : LocalOrder S (‖p‖ + 4 * C + 2) M)
    (hlarge : c + η < affineDecrease S T 0 p) :
    ∃ y ∈ Metric.ball 0 (M * T), ∃ w : Space d → ℝ,
      SpatialLipschitz (4 * C) (fun x => w x - plane p x) ∧
      (∀ z, plane p z ≤ w (y + z) ∧
        w (y + z) ≤ plane p z + (4 * C) * ‖z‖) ∧
      (∀ z h, ‖z‖ < η * T / (4 * C) → 0 < h →
        h < η * T / (4 * C) → S h w (y + z) ≤ w (y + z) - c * h) := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hpc : UniformContinuous (plane p) :=
    spatialLipschitz_uniformContinuous (norm_nonneg p) (plane_lipschitz le_rfl)
  let F := planeExcess S p c
  have hF0 : ∀ x, F x 0 = 0 := by
    intro x
    simp [F, planeExcess, hsemi.1 (plane p) hpc]
  have hFs : ∀ s ≥ 0, SpatialLipschitz C (fun x => F x s) := by
    intro s hs x y
    change |plane p x - S s (plane p) x - c * s -
      (plane p y - S s (plane p) y - c * s)| ≤ _
    rw [show plane p x - S s (plane p) x - c * s -
        (plane p y - S s (plane p) y - c * s) =
        (plane p x - plane p y) - (S s (plane p) x - S s (plane p) y) by ring]
    calc
      _ ≤ |plane p x - plane p y| + |S s (plane p) x - S s (plane p) y| :=
        abs_sub _ _
      _ ≤ ‖p‖ * ‖x - y‖ + L * ‖x - y‖ :=
        add_le_add (plane_lipschitz le_rfl x y) (hspace s hs x y)
      _ = (‖p‖ + L) * ‖x - y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCL (norm_nonneg _)
  have hFt : ∀ x s t, 0 ≤ s → 0 ≤ t → |F x s - F x t| ≤ C * |s - t| := by
    intro x s t hs ht
    change |plane p x - S s (plane p) x - c * s -
        (plane p x - S t (plane p) x - c * t)| ≤ _
    rw [show plane p x - S s (plane p) x - c * s -
        (plane p x - S t (plane p) x - c * t) =
        -(S s (plane p) x - S t (plane p) x) - c * (s - t) by ring]
    calc
      _ ≤ |-(S s (plane p) x - S t (plane p) x)| + |c * (s - t)| := abs_sub _ _
      _ ≤ A * |s - t| + |c| * |s - t| := by
        rw [abs_neg, abs_mul]
        exact add_le_add (htime x s t hs ht) le_rfl
      _ = (A + |c|) * |s - t| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCA (abs_nonneg _)
  obtain ⟨D, hDlip, hDat, hDle⟩ := contact_maximum_of_lipschitz F T M C hM hC0 hFs hFt
  have hD0 : η * T < D 0 := by
    have hcap : contactCap T M (0 : Space d) = T := by
      simp [contactCap, max_eq_left hT.le]
    have hleg := hDle 0 T ⟨hT.le, by rw [hcap]⟩
    have heq := recover_plane_evolution S hT (0 : Space d) p
    have hh := mul_lt_mul_of_pos_right hlarge hT
    change plane p 0 - S T (plane p) 0 - c * T ≤ D 0 at hleg
    nlinarith
  have hDoutside : ∀ x, M * T ≤ ‖x‖ → D x = 0 := by
    intro x hx
    have hcap : contactCap T M x = 0 := by
      unfold contactCap
      apply max_eq_right
      have hh : T ≤ ‖x‖ / M := (le_div_iff₀ hMpos).mpr (by linarith)
      linarith
    obtain ⟨s, hs, he⟩ := hDat x
    rw [hcap] at hs
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    simpa [hs0, hF0 x] using he
  have hDuc := spatialLipschitz_uniformContinuous (by positivity : 0 ≤ 2 * C) hDlip
  obtain ⟨y, hy, hymax⟩ := (isCompact_closedBall (0 : Space d) (M * T)).exists_isMaxOn
    ⟨0, by simp [Metric.mem_closedBall, mul_nonneg hMpos.le hT.le]⟩
    hDuc.continuous.continuousOn
  have hyD : η * T < D y := hD0.trans_le (hymax (by
    simp [Metric.mem_closedBall, mul_nonneg hMpos.le hT.le]))
  have hyin : y ∈ Metric.ball 0 (M * T) := by
    rw [Metric.mem_ball, dist_zero_right]
    by_contra! h
    have hh := hDoutside y h
    linarith [mul_pos hη hT]
  have hDmax : ∀ x, D x ≤ D y := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (0 : Space d) (M * T)
    · exact hymax hx
    · have hx' : M * T ≤ ‖x‖ := le_of_lt (show M * T < ‖x‖ by
        simpa [Metric.mem_closedBall] using hx)
      rw [hDoutside x hx']
      exact (mul_pos hη hT).le.trans hyD.le
  let w : Space d → ℝ := fun x => plane p (x - y) + D y - D x
  have hwsub : SpatialLipschitz (4 * C) (fun x => w x - plane p x) := by
    intro a b
    change |plane p (a - y) + D y - D a - plane p a -
      (plane p (b - y) + D y - D b - plane p b)| ≤ _
    rw [← plane_sub, ← plane_sub]
    rw [show plane p a - plane p y + D y - D a - plane p a -
        (plane p b - plane p y + D y - D b - plane p b) = D b - D a by ring,
      abs_sub_comm]
    exact (hDlip a b).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hwsp : SpatialLipschitz (‖p‖ + 4 * C + 2) w := by
    intro a b
    have he : w a - w b = (plane p a - plane p b) +
        ((w a - plane p a) - (w b - plane p b)) := by ring
    rw [he]
    calc
      _ ≤ |plane p a - plane p b| +
        |(w a - plane p a) - (w b - plane p b)| := abs_add_le _ _
      _ ≤ ‖p‖ * ‖a - b‖ + (4 * C) * ‖a - b‖ :=
        add_le_add (plane_lipschitz le_rfl a b) (hwsub a b)
      _ ≤ _ := by nlinarith [norm_nonneg (a - b)]
  refine ⟨y, hyin, w, hwsub, ?_, ?_⟩
  · intro z
    change plane p z ≤ plane p (y + z - y) + D y - D (y + z) ∧
      plane p (y + z - y) + D y - D (y + z) ≤ plane p z + (4 * C) * ‖z‖
    rw [add_sub_cancel_left]
    have hDxy := (le_abs_self (D y - D (y + z))).trans (hDlip y (y + z))
    have hDn : ‖y - (y + z)‖ = ‖z‖ := by simp
    rw [hDn] at hDxy
    exact ⟨by linarith [hDmax (y + z)], by nlinarith [mul_nonneg hC0 (norm_nonneg z)]⟩
  · intro z h hz hh hh'
    let x := y + z
    have hDxy := (le_abs_self (D y - D x)).trans (hDlip y x)
    have hdx : ‖y - x‖ = ‖z‖ := by simp [x]
    rw [hdx] at hDxy
    have hsmall : (4 * C) * ‖z‖ < η * T := by
      have := (lt_div_iff₀ (show 0 < 4 * C by positivity)).mp hz
      nlinarith
    have hDpos : η * T / 2 < D x := by linarith
    obtain ⟨s, hs, hEq⟩ := hDat x
    have hbound : D x ≤ C * s := by
      rw [hEq]
      have hf := (le_abs_self (F x s - F x 0)).trans (hFt x s 0 hs.1 le_rfl)
      simpa [hF0 x, abs_of_nonneg hs.1] using hf
    have hhs : h < s := by
      have hsmall' := (lt_div_iff₀ (show 0 < 4 * C by positivity)).mp hh'
      by_contra! hsh
      have := mul_le_mul_of_nonneg_left hsh hC0
      nlinarith
    let k := c * (s - h) + D y - plane p y
    have hbase : ∀ b ∈ Metric.closedBall x (M * h),
        w b ≤ S (s - h) (plane p) b + k := by
      intro b hb
      have hcap := contactCap_step hMpos hh.le hhs hs.2 hb
      have hd := hDle b (s - h) ⟨sub_nonneg.mpr hhs.le, hcap⟩
      change plane p b - S (s - h) (plane p) b - c * (s - h) ≤ D b at hd
      change plane p (b - y) + D y - D b ≤ S (s - h) (plane p) b + k
      rw [← plane_sub]
      dsimp [k]
      linarith
    have hsLip : SpatialLipschitz (‖p‖ + 4 * C + 2) (S (s - h) (plane p)) := by
      intro a b
      exact (hspace (s - h) (sub_nonneg.mpr hhs.le) a b).trans
        (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg p]) (norm_nonneg _))
    have hsuc := spatialLipschitz_uniformContinuous hL
      (hspace (s - h) (sub_nonneg.mpr hhs.le))
    have hloc' := hloc w (fun b => S (s - h) (plane p) b + k) hwsp
      (spatialLipschitz_add_const hsLip k) h hh x hbase
    rw [hadd h hh.le _ hsuc k, hsemi.2 (s - h) h (sub_nonneg.mpr hhs.le) hh.le _ hpc,
      sub_add_cancel] at hloc'
    change S h w x ≤ S s (plane p) x + k at hloc'
    change S h w x ≤ plane p (x - y) + D y - D x - c * h
    rw [← plane_sub]
    change D x = plane p x - S s (plane p) x - c * s at hEq
    dsimp [k] at hloc'
    nlinarith

end FiniteRange.HJ
