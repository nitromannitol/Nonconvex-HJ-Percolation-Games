import FiniteRange.Games.Assembly.StationarySingleton
import FiniteRange.Games.Assembly.GameConclusion
import Mathlib.Topology.MetricSpace.Lipschitz

/-! O2. Work sample by sample, extending the translate limit on a
countable dense set, then using finite slope nets on compact sets. -/
open Filter Set Topology
namespace FiniteRange.Games
open scoped LatticeDistance
noncomputable section
variable {Ω I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {d : ℕ}
  {q : I → J → Site d} {g : Ω → PayoffField (Site d) I J} {ω : Ω}
  {rule : Rule} {x : Site d} {p : Space d} {h : ℝ}

theorem StationaryPoint.at_start (hh : StationaryPoint q g ω rule p x h) :
    Tendsto (fun n => (sampleGame q g ω p).average rule n x) atTop (𝓝 h) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hh 0 _ (half_pos he)] with n hn
  rw [Real.dist_eq]
  exact (hn x (by simp) (by simp)).trans_lt (half_lt_self he)

def stationaryValue (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (ω : Ω) (rule : Rule) (x : Site d) (p : moveSpan q) :=
  limsup (fun n => (sampleGame q g ω p.val).average rule n x) atTop

variable [MeasurableSpace Ω]

theorem stationary_slope_extension {D : ℝ} (hD : 0<D) (hm : ∀ i j, ‖embed (q i j)‖≤D)
    {s : Set (moveSpan q)} (hd : Dense s)
    (hs : ∀ p : s, ∃ v, StationaryPoint q g ω rule p.val.val x v) :
    let V := stationaryValue q g ω rule x
    LipschitzWith (⟨D,hD.le⟩ : NNReal) V ∧
    ∀ Q : Set (moveSpan q), IsCompact Q →
      HorizonConverges (fun p : Q => translateGame q x g ω p.val) rule 0 (fun p => V p.val) := by
  classical
  choose v hv using hs
  let f := fun p => if hp : p ∈ s then v ⟨p,hp⟩ else 0
  have hf (p : s) : f p.val=v p := by simp [f,p.property]
  have lip (p r : moveSpan q) (n : ℕ) (hn : 0<n) (y : Site d) :
      |(sampleGame q g ω p.val).average rule n y-(sampleGame q g ω r.val).average rule n y|
        ≤D*dist p r := by
    rw [dist_eq_norm]
    exact average_tilt_lipschitz q g ω p.val r.val hm rule hn y
  have hLip : LipschitzOnWith (⟨D,hD.le⟩ : NNReal) f s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp r hr
    rw [Real.dist_eq,show f p=v ⟨p,hp⟩ from hf ⟨p,hp⟩,show f r=v ⟨r,hr⟩ from hf ⟨r,hr⟩]
    exact le_of_tendsto ((hv ⟨p,hp⟩).at_start.sub (hv ⟨r,hr⟩).at_start).abs
      ((eventually_gt_atTop 0).mono fun n hn => lip p r n hn x)
  obtain ⟨w,hw,heq⟩ := hLip.extend_real
  have hwe (p : s) : w p.val=v p := (heq p.property).symm.trans (hf p)
  have hbox (Q : Set (moveSpan q)) (hQ : IsCompact Q) :
      HorizonConverges (fun p : Q => translateGame q x g ω p.val) rule 0 (fun p => w p.val) := by
    intro A _ ε he
    obtain ⟨L,hL⟩ := exists_nat_gt A
    let δ := ε/(4*D)
    have hδ : 0<δ := by dsimp [δ]; positivity
    have hc : Q ⊆ ⋃ r : s, Metric.ball r.val δ := by
      intro p _
      obtain ⟨r,hr,hpr⟩ := Metric.mem_closure_iff.mp (hd p) δ hδ
      exact mem_iUnion.mpr ⟨⟨r,hr⟩,by simpa [Metric.mem_ball,dist_comm] using hpr⟩
    obtain ⟨N,hN⟩ := hQ.elim_finite_subcover (fun r : s => Metric.ball r.val δ)
      (fun _ => Metric.isOpen_ball) hc
    have H : ∀ᶠ n : ℕ in atTop, ∀ r : s, r∈N → ∀ y : Site d,
        y-x∈moveGroup q → dist (embed y) (embed x) ≤ L*n →
        |(sampleGame q g ω r.val.val).average rule n y-w r.val|≤ε/2 := by
      rw [eventually_all_finset]
      intro r _
      rw [hwe]
      exact hv r L _ (half_pos he)
    filter_upwards [H,eventually_gt_atTop 0] with n hn hn' p y hy
    obtain ⟨r,hr⟩ := mem_iUnion.mp (hN p.property)
    obtain ⟨hrN,hpr⟩ := mem_iUnion.mp hr
    have hdist : D*dist p.val r.val ≤ ε/4 := by
      apply (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hpr).le hD.le).trans_eq
      dsimp [δ]; field_simp
    have hd' : dist (embed (x+y.val)) (embed x) ≤ L*n := by
      rw [moveGroup_ambient_dist,AddSubgroup.coe_zero,embed_zero,dist_zero_right] at hy
      rw [embed_add,dist_eq_norm,add_sub_cancel_left]
      exact hy.trans (mul_le_mul_of_nonneg_right hL.le (Nat.cast_nonneg _))
    have h₁ := (lip p.val r.val n hn' (x+y.val)).trans hdist
    have h₂ := hn r hrN (x+y.val) (by simp) hd'
    have h₃ := (hw.dist_le_mul p.val r.val).trans hdist
    rw [Real.dist_eq] at h₃
    rw [translateGame_average]
    rw [abs_le] at h₁ h₂ h₃ ⊢
    constructor <;> linarith only [h₁,h₂,h₃]
  have hw' : stationaryValue q g ω rule x=w := by
    funext p
    apply Tendsto.limsup_eq
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [hbox {p} isCompact_singleton 0 le_rfl _ (half_pos he)] with n hn
    have h := hn ⟨p,rfl⟩ 0 (by simp)
    rw [translateGame_average,AddSubgroup.coe_zero,add_zero] at h
    rw [Real.dist_eq]
    exact h.trans_lt (half_lt_self he)
  dsimp only
  rw [hw']
  exact ⟨hw,hbox⟩

end
end FiniteRange.Games
