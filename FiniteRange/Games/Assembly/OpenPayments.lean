import FiniteRange.Games.Pathwise

/-! C2. A single nonanticipating plan, valid for every sequence of
announcement orders, produces a run of unit payments immediately
after at most a search turns. A stay does not consume the open edge. -/
namespace FiniteRange.Games.Counterexample
noncomputable section
variable {X : Type*} [AddCommGroup X]
  (u : Bool → X) (ω : X → Bool → Bool)

def payments :
    (n : ℕ) → MaxPlan Row Column n → MinPlan Row Column n → (Fin n → Bool) → X → List ℝ
  | 0,.nil,.nil,_,_ => []
  | n+1,.turn i im p,.turn j jm r,orders,x =>
    let k := if orders 0 then i else im j
    let l := if orders 0 then jm i else j
    payment ω x k l :: payments n (p (orders 0) k l) (r (orders 0) k l)
      (fun t => orders t.succ) (x+displacement u k l)

def ForcesPayments (n : ℕ) (x : X) (P : List ℝ → Prop) :=
  ∃ p : MaxPlan Row Column n, ∀ r orders, P (payments u ω n p r orders x)

theorem force_row {n : ℕ} {x : X} {P : List ℝ → Prop} (i : Row)
    (h : ∀ j, ForcesPayments u ω n (x+displacement u i j)
      (fun w => P (payment ω x i j::w))) : ForcesPayments u ω (n+1) x P := by
  choose p hp using h
  refine ⟨.turn i (fun _ => i) (fun _ _ j => p j),?_⟩
  rintro (_|⟨j,jm,r⟩) orders
  cases ho : orders 0
  · simpa only [payments,ho,Bool.false_eq_true,if_false] using
      hp j (r false i j) (fun t => orders t.succ)
  · simpa only [payments,ho,if_true] using
      hp (jm i) (r true i (jm i)) (fun t => orders t.succ)

theorem open_run (b n : ℕ) (x : X) (h : HasDescent u ω x b) :
    ForcesPayments u ω (b+n) x (fun w => ∃ t, w=List.replicate b 1 ++ t) := by
  induction b generalizing x with
  | zero =>
    unfold ForcesPayments
    exact ⟨(game u ω).robustMax 1 1 _ x,fun _ _ => ⟨_,rfl⟩⟩
  | succ b ih =>
    obtain ⟨i,hi,hs⟩ := h
    have hh := HasDescent.prefix u ω (Nat.le_succ b) (x:=x) ⟨i,hi,hs⟩
    rw [Nat.succ_add]
    apply force_row u ω (.descend i)
    intro j
    have hy : HasDescent u ω (x+displacement u (.descend i) j) b := by
      cases hj : j.reply i
      · simpa [displacement,hj,sub_eq_add_neg] using hs
      · simpa [displacement,hj] using hh
    obtain ⟨p,hp⟩ := ih _ hy
    refine ⟨p,fun r orders => ?_⟩
    obtain ⟨t,ht⟩ := hp r orders
    exact ⟨t,by simp [payment,hi,ht,List.replicate_succ]⟩

theorem search_then_unit_run (a b : ℕ) (x : X)
    (hh : EncounterWithin u (fun y => HasDescent u ω y b) x a) :
    ForcesPayments u ω (a+b) x (fun w => ∃ k ≤ a, ∃ t,
      w=List.replicate k 0 ++ List.replicate b 1 ++ t) := by
  induction a generalizing x with
  | zero =>
    rw [Nat.add_comm]
    obtain ⟨p,hp⟩ := open_run u ω b 0 x hh
    exact ⟨p,fun r o => ⟨0,le_rfl,hp r o⟩⟩
  | succ a ih =>
    rcases hh with h|h
    · rw [Nat.add_comm]
      obtain ⟨p,hp⟩ := open_run u ω b (a+1) x h
      exact ⟨p,fun r o => ⟨0,Nat.zero_le _,hp r o⟩⟩
    · rw [Nat.succ_add]
      apply force_row u ω .search
      intro j
      obtain ⟨p,hp⟩ := ih _ (h j.1)
      refine ⟨p,fun r o => ?_⟩
      obtain ⟨k,hk,t,ht⟩ := hp r o
      exact ⟨k+1,Nat.succ_le_succ hk,t,by simp [List.replicate_succ,payment,displacement,ht]⟩

theorem encounter_values (a b : ℕ) (ha : a<b) (x : X)
    (hh : EncounterWithin u (fun y => HasDescent u ω y b) x a) (rule : Rule) :
    1-(a:ℝ)/b ≤ (game u ω).average rule b x ∧
    ∀ r : ℝ, 0<r → r≤1 →
      (1-r)^a*(1-(1-r)^b) ≤ (game u ω).discountValue rule r x := by
  refine ⟨?_,fun _ hr hr' => encounter_discount_lower u ω rule hr hr' a b x hh⟩
  have hk (t : ℕ) (y : X) (h : EncounterWithin u (fun z => HasDescent u ω z b) y t) :
      EncounterWithin u (fun z => HasDescent u ω z (b-a)) y t := by
    induction t generalizing y with
    | zero => exact HasDescent.prefix u ω (Nat.sub_le b a) h
    | succ t ih =>
      rcases h with h|h
      · exact Or.inl (HasDescent.prefix u ω (Nat.sub_le b a) h)
      · exact Or.inr fun i => ih _ (h i)
  have h := encounter_total_lower u ω rule a (b-a) x (hk a x hh)
  rw [Nat.add_sub_of_le ha.le,Nat.cast_sub ha.le] at h
  have hb : 0<(b:ℝ) := by exact_mod_cast (Nat.zero_le a).trans_lt ha
  unfold Game.average
  rw [le_div_iff₀ hb,sub_mul,div_mul_cancel₀ _ hb.ne',one_mul]
  exact h

end
end FiniteRange.Games.Counterexample
