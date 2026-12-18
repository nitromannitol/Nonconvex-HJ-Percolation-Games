import FiniteRange.Games.OnePlayerUniform
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Int.GCD

/-! L8. Positive forceable lengths of gcd one generate every sufficiently
large positive displacement. Reduce integer Bézout coefficients modulo
one selected generator and pad by copies of that generator. -/
open scoped BigOperators
namespace FiniteRange.Games
noncomputable section

theorem gcd_mem_integer_group {K : Type*} (e : K→ℕ) (s : Finset K) :
    ((s.gcd e : ℕ):ℤ)∈AddSubgroup.closure (Set.range fun i => (e i:ℤ)) := by
  classical
  let H := AddSubgroup.closure (Set.range fun i => (e i:ℤ))
  change _∈H
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.gcd_insert]
    change ((Nat.gcd (e i) (s.gcd e):ℕ):ℤ)∈H
    rw [Nat.gcd_eq_gcd_ab]
    have he : (e i:ℤ)∈H := AddSubgroup.subset_closure ⟨i,rfl⟩
    have h₁ := H.zsmul_mem he (Nat.gcdA (e i) (s.gcd e))
    have h₂ := H.zsmul_mem ih (Nat.gcdB (e i) (s.gcd e))
    simpa only [zsmul_eq_mul,Int.cast_id, mul_comm] using H.add_mem h₁ h₂

theorem positive_gcd_padding {K : Type*} [Fintype K] [Nonempty K] (e : K→ℕ)
    (he : ∀ i, 0<e i) (hgcd : Finset.univ.gcd e=1) :
    ∃ k : ℕ, 1≤k ∧ ∀ n≥k, ∃ m : K→ℕ, n=∑ i, m i*e i := by
  classical
  let i₀ : K := Classical.choice inferInstance
  let d := e i₀
  have hd : 0<d := he _
  have hd' : 0<(d:ℤ) := by exact_mod_cast hd
  have hone : (1:ℤ)∈AddSubgroup.closure (Set.range fun i => (e i:ℤ)) := by
    have hh := gcd_mem_integer_group e Finset.univ
    rwa [hgcd,Nat.cast_one] at hh
  obtain ⟨u,hu⟩ := closure_range_integer_sum (fun i => (e i:ℤ)) 1 hone
  simp only [zsmul_eq_mul,Int.cast_id] at hu
  let k := d*(∑ i, e i)+1
  refine ⟨k,by dsimp [k]; omega,?_⟩
  intro n hn
  let v := fun i => (((n:ℤ)*u i)%(d:ℤ)).toNat
  let Q := ∑ i, ((n:ℤ)*u i)/(d:ℤ)*(e i:ℤ)
  have hv (i : K) : (v i:ℤ)=(n:ℤ)*u i%(d:ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hd'.ne')
  have hsmall (i : K) : v i≤d := by
    have hh := Int.emod_lt_of_pos ((n:ℤ)*u i) hd'
    rw [← hv i] at hh
    exact_mod_cast hh.le
  have hsum : (∑ i,v i*e i)≤d*(∑ i,e i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right (e i) (hsmall i)
  have heq : (n:ℤ)=(∑ i,(v i:ℤ)*(e i:ℤ))+(d:ℤ)*Q := by
    calc
      (n:ℤ) = (n:ℤ)*∑ i,u i*(e i:ℤ) := by rw [← hu,mul_one]
      _ = ∑ i, ((n:ℤ)*u i)*(e i:ℤ) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = ∑ i, ((v i:ℤ)+(d:ℤ)*(((n:ℤ)*u i)/(d:ℤ)))*(e i:ℤ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hv i,Int.emod_add_mul_ediv]
      _ = _ := by dsimp [Q]; simp only [add_mul,Finset.sum_add_distrib,Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro i _; ring
  have hQ : 0≤Q := by
    have hh : (∑ i,(v i:ℤ)*(e i:ℤ))≤(n:ℤ) := by exact_mod_cast (hsum.trans (by dsimp [k] at hn; omega))
    by_contra! hneg
    have hh' := mul_neg_of_pos_of_neg hd' hneg
    linarith only [heq,hh,hh']
  refine ⟨fun i => v i+(if i=i₀ then Q.toNat else 0),?_⟩
  have hQ' : (Q.toNat:ℤ)=Q := Int.toNat_of_nonneg hQ
  have hpad : (∑ i, (if i=i₀ then Q.toNat else 0)*e i)=Q.toNat*d := by
    rw [Finset.sum_eq_single i₀]
    · simp [d]
    · intro i _ hi; simp [hi]
    · simp
  simp only [add_mul,Finset.sum_add_distrib,hpad]
  exact_mod_cast (show (n:ℤ)=(∑ i,(v i:ℤ)*(e i:ℤ))+(Q.toNat:ℤ)*(d:ℤ) by rw [hQ',mul_comm Q]; exact heq)

theorem line_length_sum_comparison {K : Type*} [Fintype K] (e : K→ℕ) (f : ℤ→ℝ)
    {C : ℝ} (_hC : 0≤C)
    (hdir : ∀ i x, f x-f (x+(e i:ℤ))≤C*(e i:ℝ))
    (m : K→ℕ) (x : ℤ) :
    f x-f (x+(∑ i,m i*(e i):ℕ))≤C*(∑ i,(m i:ℝ)*(e i:ℝ)) := by
  classical
  have hiter (i : K) (n : ℕ) (y : ℤ) : f y-f (y+(n:ℤ)*(e i:ℤ))≤C*(n:ℝ)*(e i:ℝ) := by
    induction n generalizing y with
    | zero => simp
    | succ n ih =>
      have hh := ih (y+(e i:ℤ))
      have he : y+(e i:ℤ)+(n:ℤ)*(e i:ℤ)=y+((n+1:ℕ):ℤ)*(e i:ℤ) := by push_cast; ring
      rw [he] at hh
      push_cast
      have he' : y+((n:ℤ)+1)*(e i:ℤ)=y+(e i:ℤ)+(n:ℤ)*(e i:ℤ) := by ring
      rw [he']
      rw [← he] at hh
      linarith only [hh,hdir i y]
  have hchain (s : Finset K) (y : ℤ) :
      f y-f (y+∑ i∈s,(m i:ℤ)*(e i:ℤ))≤C*(∑ i∈s,(m i:ℝ)*(e i:ℝ)) := by
    induction s using Finset.induction_on generalizing y with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,← add_assoc]
      have hh := ih (y+(m i:ℤ)*(e i:ℤ))
      linarith only [hh,hiter i (m i) y]
  push_cast
  exact hchain Finset.univ x

theorem line_gcd_ordered_comparison {K : Type*} [Fintype K] [Nonempty K] (e : K→ℕ)
    (he : ∀ i, 0<e i) (hgcd : Finset.univ.gcd e=1) :
    ∃ k : ℕ, 1≤k ∧ ∀ (f : ℤ→ℝ) (C : ℝ), 0≤C →
      (∀ i x, f x-f (x+(e i:ℤ))≤C*(e i:ℝ)) →
        ∀ x z, (k:ℤ)≤z-x → f x-f z≤C*((z-x:ℤ):ℝ) := by
  obtain ⟨k,hk,hpad⟩ := positive_gcd_padding e he hgcd
  refine ⟨k,hk,fun f C hC hdir x z hxz => ?_⟩
  let n := (z-x).toNat
  have hn : (n:ℤ)=z-x := Int.toNat_of_nonneg (by omega)
  obtain ⟨m,hm⟩ := hpad n (by omega)
  have hh := line_length_sum_comparison e f hC hdir m x
  have he' : ((∑ i,m i*e i:ℕ):ℤ)=z-x := by rw [← hm,hn]
  have hreal : (∑ i,(m i:ℝ)*(e i:ℝ))=((z-x:ℤ):ℝ) := by
    exact_mod_cast he'
  rw [he',show x+(z-x)=z by omega,hreal] at hh
  exact hh

end
end FiniteRange.Games
