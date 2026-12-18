import FiniteRange.Games.Assembly.FiniteDirectedPath
import Mathlib.Data.Int.Interval

/-! L8, Step 2. Excursions of the stationary allowed-successor relation
below k either reach the left exterior threshold or yield a closed set
of retained lower offsets. Bounding a first passage uses only the finite
integer band prior to that passage. -/
namespace FiniteRange.Games

/-- A path starts in [k,k+D] and all proper intermediate sites are
strictly between lo and k. Its terminal site may be outside this interval. -/
def LineExcursion (R : ℤ → ℤ → Prop) (lo k D x y : ℤ) : Prop :=
  k ≤ x ∧ x ≤ k+D ∧ ∃ n : ℕ, 0 < n ∧ ∃ v : ℕ → ℤ,
    v 0=x ∧ v n=y ∧ (∀ i<n, R (v i) (v (i+1))) ∧
    ∀ i, 0<i → i<n → lo < v i ∧ v i < k

/-- Loop-erased excursion height. The start plus the strictly interior
integer sites give precisely k−lo possible nonterminal vertices. -/
theorem line_excursion_height (R : ℤ → ℤ → Prop) (W : ℤ → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hstep : ∀ x y, R x y → W y ≤ W x+B)
    {lo k D x y : ℤ} (hlo : lo < k) (hpath : LineExcursion R lo k D x y) :
    W y ≤ W x+B*((k-lo:ℤ):ℝ) := by
  obtain ⟨hx,hx',n,hn,v,hv0,hvn,hv,hinter⟩ := hpath
  let S := insert x (Finset.Ioo lo k)
  have hp : BoundedPath R S x y n := by
    refine ⟨v,hv0,hvn,fun i hi => ⟨?_,hv i hi⟩⟩
    by_cases h0 : i=0
    · subst i
      simp [S,hv0]
    · exact Finset.mem_insert_of_mem (Finset.mem_Ioo.mpr (hinter i (by omega) hi))
  have hs : (S.card:ℤ) ≤ k-lo := by
    have hh := Finset.card_insert_le x (Finset.Ioo lo k)
    have hcast : (S.card:ℤ) ≤ ((Finset.Ioo lo k).card:ℤ)+1 := by exact_mod_cast hh
    rw [Int.card_Ioo_of_lt lo k hlo] at hcast
    omega
  refine (boundedPath_height R S W hB hstep ⟨n,hp⟩).trans ?_
  have hc : (S.card:ℝ) ≤ ((k-lo:ℤ):ℝ) := by exact_mod_cast hs
  gcongr

/-- A path to the left exterior supplies a first passage below z-k.
The landing is at distance between k and k+D to the left of z. -/
theorem line_excursion_first_passage (R : ℤ → ℤ → Prop) {r k D x y z : ℤ}
    (hk : 0 < k) (hz₁ : -r ≤ z) (hz₂ : z<k)
    (hjump : ∀ x y, R x y → |y-x| ≤ D)
    (hp : LineExcursion R (-r-k) k D x y) (hy : y ≤ -r-k) :
    ∃ y', z-k-D ≤ y' ∧ y' ≤ z-k ∧ LineExcursion R (z-k) k D x y' := by
  classical
  obtain ⟨hx,hx',n,hn,v,hv0,hvn,hv,hinter⟩ := hp
  have he : ∃ i : ℕ, i≤n ∧ v i≤z-k := ⟨n,le_rfl,by rw [hvn]; omega⟩
  let i := Nat.find he
  obtain ⟨hi,hvi⟩ := Nat.find_spec he
  change i ≤ n at hi
  change v i ≤ z-k at hvi
  have hi0 : 0 < i := by
    by_contra! h
    have hzero : i=0 := by omega
    rw [hzero,hv0] at hvi
    omega
  have hprev : z-k < v (i-1) := by
    by_contra! h
    exact Nat.find_min he (show i-1<i by omega) ⟨by omega,h⟩
  have hstep := hjump _ _ (hv (i-1) (by omega))
  rw [show i-1+1=i by omega] at hstep
  refine ⟨v i,by linarith [(abs_le.mp hstep).1],hvi,hx,hx',i,hi0,v,hv0,rfl,?_ ,?_⟩
  · exact fun j hj => hv j (hj.trans_le hi)
  intro j hj hj'
  refine ⟨?_,(hinter j hj (hj'.trans_le hi)).2⟩
  by_contra! h
  exact Nat.find_min he hj' ⟨hj'.le.trans hi,h⟩

/-- Reaching the left exterior gives the height bound on every required
left offset by ordered comparison from the first crossing of z-k. -/
theorem line_left_bound_of_exit (R : ℤ → ℤ → Prop) (W : ℤ → ℝ) {B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hstep : ∀ x y, R x y → W y ≤ W x+B)
    {r k D x y z : ℤ} (hk : 0 < k) (hz₁ : -r ≤ z) (hz₂ : z<k)
    (hjump : ∀ x y, R x y → |y-x| ≤ D)
    (hordered : ∀ x z : ℤ, k ≤ z-x → W z-W x ≤ C*((z-x:ℤ):ℝ))
    (hp : LineExcursion R (-r-k) k D x y) (hy : y ≤ -r-k)
    (hx : W x ≤ C*((k+D:ℤ):ℝ)) :
    W z ≤ 2*C*((k+D:ℤ):ℝ)+B*(2*(k:ℝ)+|(z:ℝ)|) := by
  obtain ⟨y',hy'₁,hy'₂,hpath⟩ := line_excursion_first_passage R hk hz₁ hz₂ hjump hp hy
  have hheight := line_excursion_height R W hB hstep (show z-k<k by omega) hpath
  have hO := hordered y' z (by omega)
  have hlen : ((z-y':ℤ):ℝ) ≤ ((k+D:ℤ):ℝ) := by exact_mod_cast (show z-y'≤k+D by omega)
  have hzlen : ((k-(z-k):ℤ):ℝ) ≤ 2*(k:ℝ)+|(z:ℝ)| := by push_cast; linarith [neg_le_abs (z:ℝ)]
  nlinarith [mul_le_mul_of_nonneg_left hlen hC,mul_le_mul_of_nonneg_left hzlen hB]

/-- A retained excursion can take one more step whenever its previous
endpoint remains strictly within the band. -/
theorem line_excursion_append (R : ℤ → ℤ → Prop) {lo k D x y z : ℤ}
    (hp : LineExcursion R lo k D x y) (hy₁ : lo<y) (hy₂ : y<k) (hstep : R y z) :
    LineExcursion R lo k D x z := by
  obtain ⟨hx,hx',n,hn,v,hv0,hvn,hv,hinter⟩ := hp
  let u := fun i : ℕ => if i≤n then v i else z
  refine ⟨hx,hx',n+1,by omega,u,by simp [u,hv0],by simp [u],?_ ,?_⟩
  · intro i hi
    by_cases hin : i<n
    · simpa [u,hin.le,show i+1≤n by omega] using hv i hin
    · have he : i=n := by omega
      subst i
      simpa [u,hvn] using hstep
  intro i hi hin
  by_cases hlt : i<n
  · simpa [u,hlt.le] using hinter i hi hlt
  · have he : i=n := by omega
    subst i
    simpa [u,hvn] using And.intro hy₁ hy₂

/-- If no excursion reaches the left exterior, every reached lower
site is retained under the chosen plan, and its height stays bounded.
In particular the retained region can safely be used in the one-turn
comparison whenever the uniform bound is less than the contact cutoff. -/
theorem line_retained_region (R : ℤ → ℤ → Prop) (W : ℤ → ℝ) {B C : ℝ}
    (hB : 0 ≤ B) (_hC : 0 ≤ C) (hstep : ∀ x y, R x y → W y ≤ W x+B)
    {r k D : ℤ} (hr : 0 ≤ r) (hk : 0 < k)
    (hstart : ∀ x, k≤x → x≤k+D → W x ≤ C*((k+D:ℤ):ℝ))
    (hnoexit : ∀ x y, LineExcursion R (-r-k) k D x y → -r-k<y) :
    let L := {z : ℤ | z<k ∧ ∃ x, LineExcursion R (-r-k) k D x z}
    (∀ z ∈ L, -r-k<z ∧ W z ≤ C*((k+D:ℤ):ℝ)+B*((r+2*k:ℤ):ℝ)) ∧
    (∀ z ∈ L, ∀ y, R z y → y∈L ∨ k≤y) := by
  dsimp only
  constructor
  · rintro z ⟨hzk,x,hp⟩
    have h₁ := hnoexit x z hp
    have hh := line_excursion_height R W hB hstep (show -r-k<k by omega) hp
    have he : k-(-r-k)=r+2*k := by omega
    rw [he] at hh
    exact ⟨h₁,by linarith [hstart x hp.1 hp.2.1]⟩
  intro z hz y hy
  obtain ⟨hzk,x,hp⟩ := hz
  by_cases hyk : y<k
  · exact Or.inl ⟨hyk,x,line_excursion_append R hp (hnoexit x z hp) hzk hy⟩
  · exact Or.inr (le_of_not_gt hyk)

end FiniteRange.Games
