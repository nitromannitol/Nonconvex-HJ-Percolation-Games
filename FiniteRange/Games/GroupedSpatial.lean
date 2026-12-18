import FiniteRange.Games.DirectionChain
import FiniteRange.Games.PairSpatialTail

/-! S4: a finite collection of grouped directional comparisons gives the
ordered comparison at every pair of starts whose displacement is a
nonnegative sum with total multiplicity proportional to its length.
The enlarged ball contains all the intermediate starts. -/

open MeasureTheory

namespace FiniteRange.Games

noncomputable section

variable {Ω I J K : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype K] [Nonempty K] {d : ℕ}

theorem directionPath_distance (e : K → Site d) (m : K → ℕ) (x : Site d) (s : Finset K)
    {D : ℝ} (hD : 0≤D) (he : ∀ i, ‖embed (e i)‖≤D) :
    dist (embed (directionPath e m x s)) (embed x)≤D*∑ i : K, (m i:ℝ) := by
  have hm : embed (∑ i∈s,m i • e i)=∑ i∈s,(m i:ℝ) • embed (e i) := by
    change siteEmbedHom d (∑ i∈s,m i • e i)=_
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_nsmul,← Nat.cast_smul_eq_nsmul ℝ]
    rfl
  rw [directionPath,embed_add,dist_eq_norm,add_sub_cancel_left,hm]
  calc
    _ ≤ ∑ i∈s, ‖(m i:ℝ) • embed (e i)‖ := norm_sum_le _ _
    _ ≤ ∑ i∈s, (m i:ℝ)*D := Finset.sum_le_sum fun i _ => by
      rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (he i) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        (fun i _ _ => Nat.cast_nonneg (α := ℝ) (m i))
      nlinarith [mul_le_mul_of_nonneg_right h hD]

/-- The comparison combines all finite directions' good events. A
relative age interval is included via the deterministic lower bound on n. -/
theorem grouped_spatial_comparison (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (rule : Rule) (e : K → Site d) (S : ℝ) (R A : ℕ) (hA : 0<A)
    {L H : ℝ} (hL : 0≤L) (hH : 0≤H) (he : ∀ i, ‖embed (e i)‖≤L)
    {ε : ℝ} (hε : 0<ε)
    (hdir : ∀ i : K, ∀ η b : ℝ, 0<η → 0<b → ∀ D : ℕ,
      ∃ B C c : ℝ, 0≤B∧0<C∧0<c∧∀ N : ℕ, 0<N → ∃ E : Set Ω,
        μ.real E≤C*Real.exp (-c*N)∧
        ∀ ω∉E, ∀ p : Space d, ‖p‖≤S → ∀ n m : ℕ, ∀ x : Site d,
          dist (embed x) 0≤D*N → dist (embed (x+m • e i)) 0≤D*N →
          (sampleGame q g ω p).total rule n x-(sampleGame q g ω p).total rule n (x+m • e i)≤
            η*n+B*m+b*N) :
    ∃ B C c : ℝ, 0≤B∧0<C∧0<c∧∀ N : ℕ, 0<N → ∃ E : Set Ω,
      μ.real E≤C*Real.exp (-c*N)∧∀ ω∉E, ∀ p : Space d, ‖p‖≤S →
      ∀ n : ℕ, 0<n → (N:ℝ)≤A*n → ∀ x y : Site d,
      dist (embed x) 0≤R*N → dist (embed y) 0≤R*N →
      (∃ m : K → ℕ, y=x+directionSum e m ∧
        (∑ i : K, (m i:ℝ))≤H*dist (embed x) (embed y)) →
      (sampleGame q g ω p).average rule n x-(sampleGame q g ω p).average rule n y≤
        ε+B*dist (embed x) (embed y)/n := by
  classical
  let k : ℝ := Fintype.card K
  have hk : 0<k := by dsimp [k]; exact_mod_cast Fintype.card_pos
  let b := ε/(2*k*(A:ℝ))
  let η := ε/(2*k)
  have hη : 0<η := by dsimp [η]; positivity
  have hb : 0<b := by dsimp [b]; positivity
  obtain ⟨D,hD⟩ := exists_nat_gt (R+2*L*H*R)
  choose B C c hB hC hc hgood using fun i => hdir i η b hη hb D
  let B' := finiteMax B
  let C' := ∑ i, C i
  let c' := finiteMin c
  have hB' : 0≤B' := hB (argmax B)
  have hC' : 0<C' := Finset.sum_pos (fun i _ => hC i) Finset.univ_nonempty
  have hc' : 0<c' := hc (argmin c)
  refine ⟨B'*H,C',c',mul_nonneg hB' hH,hC',hc',?_⟩
  intro N hN
  choose E hE hcomp using fun i => hgood i N hN
  refine ⟨⋃ i,E i,?_,?_⟩
  · calc
      _ ≤ ∑ i, μ.real (E i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ i,C i*Real.exp (-c'*N) :=
        Finset.sum_le_sum fun i _ => (hE i).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by
            have h := mul_le_mul_of_nonneg_right (finiteMin_le c i) (Nat.cast_nonneg (α := ℝ) N)
            linarith)) (hC i).le)
      _ = _ := by rw [← Finset.sum_mul]
  · intro ω hω p hp n hn hnN x y hx hy hrep
    obtain ⟨m,hxy,hm⟩ := hrep
    have hdist : dist (embed x) (embed y)≤2*R*N := by linarith [dist_triangle (embed x) 0 (embed y),dist_comm (0:Space d) (embed y)]
    have hpath (s : Finset K) : dist (embed (directionPath e m x s)) 0≤D*N := by
      have h := directionPath_distance e m x s hL he
      have h' := mul_le_mul_of_nonneg_left hm hL
      have h'' := mul_le_mul_of_nonneg_left hdist (mul_nonneg hL hH)
      have hD' := mul_le_mul_of_nonneg_right hD.le (Nat.cast_nonneg (α := ℝ) N)
      nlinarith [dist_triangle (embed (directionPath e m x s)) (embed x) 0]
    have hchain := direction_chain e m (fun z => (sampleGame q g ω p).total rule n z) x (η*n+b*N) B
      (fun s i hi => by
        have he' : directionPath e m x (insert i s)=directionPath e m x s+m i • e i := by
          simp [directionPath,Finset.sum_insert hi]; abel
        have h := hcomp i ω (fun h => hω (Set.mem_iUnion.mpr ⟨i,h⟩)) p hp n (m i)
          (directionPath e m x s) (hpath s) (by rw [← he']; exact hpath (insert i s))
        linarith)
    rw [← hxy] at hchain
    have hcoeff : (∑ i, B i*m i)≤B'*H*dist (embed x) (embed y) := by
      calc
        _ ≤ ∑ i,B'*m i := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
          (le_finiteMax B i) (Nat.cast_nonneg _)
        _ = B'*∑ i : K,(m i:ℝ) := by rw [Finset.mul_sum]
        _ ≤ _ := (mul_le_mul_of_nonneg_left hm hB').trans_eq (by ring)
    have hnR : (0:ℝ)<n := by exact_mod_cast hn
    have hη' : k*η=ε/2 := by dsimp [η]; field_simp
    have hb' : k*b*(A:ℝ)=ε/2 := by
      have ha' : (A:ℝ)≠0 := by exact_mod_cast hA.ne'
      dsimp [b]; field_simp
    have hsmall : k*(η*n+b*N)≤ε*n := by
      have h := mul_le_mul_of_nonneg_left hnN (show 0≤k*b by positivity)
      nlinarith [hη',hb']
    unfold Game.average
    rw [← sub_div]
    apply (div_le_iff₀ hnR).mpr
    rw [add_mul,div_mul_cancel₀ _ hnR.ne']
    dsimp [k] at hsmall
    linarith

end
end FiniteRange.Games
