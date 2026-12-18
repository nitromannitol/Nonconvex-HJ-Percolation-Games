import FiniteRange.Games.OnePlayer

/-! O2: if every closed path has nonpositive adjusted reward, loops
can be erased from an unrestricted path without decreasing its adjusted
reward. The remaining path has distinct visited vertices. -/

namespace FiniteRange.Games

noncomputable section

variable {X A : Type*} [AddCommGroup X]

def pathVertices (q : A → X) (x : X) : List A → List X
  | [] => [x]
  | i::w => x::pathVertices q (x+q i) w

theorem pathVertices_length (q : A → X) (x : X) (w : List A) :
    (pathVertices q x w).length=w.length+1 := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => simp [pathVertices,ih]

theorem pathVertices_suffix (q : A → X) (x : X) (u v : List A) :
    (pathVertices q (x+pathDisplacement q u) v).Sublist (pathVertices q x (u++v)) := by
  induction u generalizing x with
  | nil => simp [pathDisplacement]
  | cons i u ih =>
    have he : x+pathDisplacement q (i::u)=x+q i+pathDisplacement q u := by
      simp [pathDisplacement,add_assoc]
    rw [he,List.cons_append,pathVertices]
    exact (ih (x+q i)).cons _

theorem mem_pathVertices_split (q : A → X) (x z : X) (w : List A)
    (hz : z∈pathVertices q x w) : ∃ u v : List A, w=u++v ∧ x+pathDisplacement q u=z := by
  induction w generalizing x with
  | nil =>
    have he : z=x := by simpa [pathVertices] using hz
    exact ⟨[],[],rfl,by simp [pathDisplacement,he]⟩
  | cons i w ih =>
    rcases List.mem_cons.mp hz with h|h
    · exact ⟨[],i::w,rfl,by simp [pathDisplacement,h]⟩
    · obtain ⟨u,v,hw,hu⟩ := ih (x+q i) h
      refine ⟨i::u,v,by simp [hw],?_⟩
      simpa [pathDisplacement,add_assoc] using hu

/-- Every path can be replaced by a simple path of no greater length with
at least its adjusted reward, with its original endpoint retained. -/
theorem cycle_erasure (q : A → X) (g : X → A → ℝ)
    (hcycle : ∀ x w, pathDisplacement q w=0 → pathReward q g x w≤0)
    (x : X) (w : List A) :
    ∃ v : List A, v.length≤w.length ∧ pathDisplacement q v=pathDisplacement q w ∧
      (pathVertices q x v).Nodup ∧ pathReward q g x w≤pathReward q g x v := by
  classical
  induction w generalizing x with
  | nil => exact ⟨[],le_rfl,rfl,by simp [pathVertices],le_rfl⟩
  | cons i w ih =>
    obtain ⟨v,hlen,hdisp,hnodup,hreward⟩ := ih (x+q i)
    have hcons : pathReward q g x (i::w)≤pathReward q g x (i::v) :=
      add_le_add_right hreward _
    by_cases hx : x∈pathVertices q (x+q i) v
    · obtain ⟨u,r,he,he'⟩ := mem_pathVertices_split q (x+q i) x v hx
      have hzero : pathDisplacement q (i::u)=0 := by
        simp only [pathDisplacement,List.map_cons,List.sum_cons] at he' ⊢
        exact add_left_cancel (show x+(q i+(u.map q).sum)=x+0 by simpa [add_assoc] using he')
      have hsz : i::v=(i::u)++r := by rw [he,List.cons_append]
      refine ⟨r,by rw [he,List.length_append] at hlen; simp; omega,?_,?_,?_⟩
      · have hh := pathDisplacement_append q (i::u) r
        rw [hzero,zero_add,← hsz] at hh
        rw [hh.symm]
        simp only [pathDisplacement,List.map_cons,List.sum_cons] at hdisp ⊢
        rw [hdisp]
      · rw [he] at hnodup
        exact hnodup.sublist (by simpa [he'] using pathVertices_suffix q (x+q i) u r)
      · apply hcons.trans
        rw [hsz,pathReward_append,hzero,add_zero]
        exact add_le_of_nonpos_left (hcycle x (i::u) hzero)
    · refine ⟨i::v,by simp; omega,?_,List.nodup_cons.mpr ⟨hx,hnodup⟩,hcons⟩
      simp only [pathDisplacement,List.map_cons,List.sum_cons]
      exact congrArg (q i+·) hdisp

end
end FiniteRange.Games
