import FiniteRange.Games.LineContradiction

/-! L2/L5: running minima of penalized profiles. A strict drop identifies
a low-root witness and is charged to the one-sided visiting cost. -/

namespace FiniteRange.Games

noncomputable section

def runningMin (F : ℤ → ℝ) (ε : ℝ) (r k : ℤ) : ℝ :=
  sInf ((fun z : ℤ => F z+ε*((r-z:ℤ):ℝ)) '' Set.Iic k)

theorem runningMin_attained (F : ℤ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hF : ∀ x, |F x| ≤ B) (r k : ℤ) :
    ∃ z ≤ k, runningMin F ε r k = F z+ε*((r-z:ℤ):ℝ) ∧
      ∀ x ≤ k, F z+ε*((r-z:ℤ):ℝ) ≤ F x+ε*((r-x:ℤ):ℝ) := by
  let G := fun z : ℤ => F k-F (k+z)
  have hG0 : G 0=0 := by simp [G]
  have hG (z : ℤ) : G z ≤ 2*B := by
    dsimp [G]
    linarith [(abs_le.mp (hF k)).2,(abs_le.mp (hF (k+z))).1]
  obtain ⟨z,hz,_,hmax⟩ := penalized_max G {x | x≤0} (by simp) hG0 (2*B) hG hε
  have hzle : z≤0 := hz
  let y := k+z
  have hyle : y≤k := by dsimp [y]; omega
  have hmin (x : ℤ) (hx : x≤k) :
      F y+ε*((r-y:ℤ):ℝ) ≤ F x+ε*((r-x:ℤ):ℝ) := by
    have ht := hmax (x-k) (by simp; omega)
    have hz' : (z:ℝ)≤0 := by exact_mod_cast hzle
    have hx' : ((x-k:ℤ):ℝ)≤0 := by exact_mod_cast (by omega : x-k≤0)
    rw [abs_of_nonpos hz',abs_of_nonpos hx'] at ht
    dsimp [G] at ht
    rw [show k+(x-k)=x by omega] at ht
    dsimp [y]
    push_cast at ht ⊢
    linarith
  refine ⟨y,hyle,?_,hmin⟩
  unfold runningMin
  apply le_antisymm
  · apply csInf_le
    · refine ⟨F y+ε*((r-y:ℤ):ℝ),?_⟩
      rintro v ⟨x,hx,rfl⟩
      exact hmin x hx
    · exact ⟨y,hyle,rfl⟩
  · apply le_csInf
    · exact ⟨F y+ε*((r-y:ℤ):ℝ),y,hyle,rfl⟩
    · rintro v ⟨x,hx,rfl⟩
      exact hmin x hx

theorem runningMin_le_candidate (F : ℤ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hF : ∀ x, |F x|≤B) (r k x : ℤ) (hx : x≤k) :
    runningMin F ε r k ≤ F x+ε*((r-x:ℤ):ℝ) := by
  obtain ⟨z,hz,he,hmin⟩ := runningMin_attained F hε hF r k
  exact he.trans_le (hmin x hx)

theorem runningMin_antitone (F : ℤ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hF : ∀ x, |F x|≤B) (r : ℤ) : Antitone (runningMin F ε r) := by
  intro k k' hk
  obtain ⟨z,hz,he,_⟩ := runningMin_attained F hε hF r k
  exact he ▸ runningMin_le_candidate F hε hF r k' z (hz.trans hk)

theorem runningMin_strict_drop (F : ℤ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hF : ∀ x, |F x|≤B) (r k : ℤ)
    (hdrop : runningMin F ε r k < runningMin F ε r (k-1)) :
    runningMin F ε r k = F k+ε*((r-k:ℤ):ℝ) ∧
      ∀ z ≤ k, -ε*((k-z:ℤ):ℝ) ≤ F z-F k := by
  obtain ⟨y,hy,he,hmin⟩ := runningMin_attained F hε hF r k
  have hyk : y=k := by
    by_contra! hne
    have hy' : y≤k-1 := by omega
    have h := runningMin_le_candidate F hε hF r (k-1) y hy'
    rw [← he] at h
    exact (not_lt_of_ge h) hdrop
  subst y
  refine ⟨he,?_⟩
  intro z hz
  have h := hmin z hz
  push_cast at h ⊢
  linarith

/-- At a strict running-minimum drop, the loss is at most the one-sided
cost over a shift m, plus the linear penalty for that shift. -/
theorem runningMin_drop_charge (F K : ℤ → ℝ) {ε B : ℝ} (hε : 0<ε)
    (hF : ∀ x, |F x|≤B) {m : ℤ} (hm : 0<m)
    (hcost : ∀ x, F x-F (x+m) ≤ K x) (r k : ℤ)
    (hdrop : runningMin F ε r k < runningMin F ε r (k-1)) :
    runningMin F ε r (k-1)-runningMin F ε r k ≤ K (k-m)+ε*m := by
  have hmark := runningMin_strict_drop F hε hF r k hdrop
  have hprev := runningMin_le_candidate F hε hF r (k-1) (k-m) (by omega)
  have hcost' := hcost (k-m)
  rw [sub_add_cancel] at hcost'
  rw [hmark.1]
  push_cast at hprev ⊢
  linarith

/-- A drop below a prescribed crossing level marks its departure as a
low-root witness. The additional comparison with r ensures the original
unpenalized height is below the same level. -/
theorem runningMin_low_mark (F : ℤ → ℝ) {ε B level : ℝ} (hε : 0<ε)
    (hF : ∀ x, |F x|≤B) {r k : ℤ} (hkr : k≤r)
    (hdrop : runningMin F ε r k < runningMin F ε r (k-1))
    (hlevel : runningMin F ε r k < level) :
    F k < level ∧ ∀ z≤k, -ε*((k-z:ℤ):ℝ) ≤ F z-F k := by
  obtain ⟨he,hmark⟩ := runningMin_strict_drop F hε hF r k hdrop
  refine ⟨?_,hmark⟩
  rw [he] at hlevel
  exact (le_add_of_nonneg_right (mul_nonneg hε.le
    (by exact_mod_cast (show 0≤r-k by omega)))).trans_lt hlevel

end
end FiniteRange.Games
