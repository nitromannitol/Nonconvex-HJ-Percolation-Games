import FiniteRange.Games.BlockResponse
import FiniteRange.Games.CorrectedBlock
import FiniteRange.Games.TreeShortfall
import FiniteRange.Games.RecordMarks

/-! O4. Use the actual fixed-block Min policy and the fieldwise record
count to prove the upper comparison for every number of full blocks. -/

open scoped Classical
namespace FiniteRange.Games
noncomputable section
namespace TurnTree
variable {A X : Type*} [AddCommGroup X]

def shortBlock (height : A→ℝ) (a : ℝ) (l : ℕ) (w : List A) : ℝ :=
  if (w.map height).sum<a*l then 1 else 0

theorem retained_upper_blocks (tree : TurnTree A) (q : A→X) (g : X→A→ℝ)
    (f height : A→ℝ) (T : TurnTree A) (l B : ℕ) (x : X)
    (mark : X→Prop) {M v δ θ C κ η a : ℝ} (hM : 0≤M) (hC : 0≤C)
    (hκ : 0<κ) (hgap : tree.separatedGaps f κ) (hf : tree.value f=0)
    (hret : tree.orderedRetained f=T) (hpay : ∀ y b, |g y b|≤M)
    (hvalue : ∀ y, T.total q g l y≤v*l+δ+2*(M*l)*(if mark y then (1:ℝ) else 0))
    (hshort : (T.pathTree l).cooperate (shortBlock height a l)≤η)
    (hcharge : 2*(M*l)*C≤κ-2*(M*l))
    (hrecord : ∀ w : List (List A×Bool), w.length=B → (∀ a∈w,a.1.length=l) →
      (∑ i∈Finset.range B,slowCount (fun i => mark (blockStarts q x w i)) i)≤
        θ*B+C*(∑ i∈Finset.range B,slowCount (fun i =>
          (blockAt w i).2=true ∨ ((blockAt w i).1.map height).sum<a*l) i)) :
    tree.total q (fun y b => g y b+f b) (l*B) x≤
      (v*l+δ+2*(M*l)*θ+2*(M*l)*C*η)*B := by
  let block := tree.pathTree l
  let pure := fun w : List A => (w.map f).sum
  let r := fun y (w : List A) => pathPay q g y (w.take l)
  let s := shortBlock height a l
  let L := 2*(M*l)*C
  let charge := fun y => 2*(M*l)*(if mark y then (1:ℝ) else 0)
  have hR : 0≤2*(M*l) := by positivity
  have hL : 0≤L := by dsimp [L]; positivity
  have hgap' : block.separatedGaps pure κ := tree.separatedGaps_pathTree f κ hgap l
  have hf' : block.value pure=0 := by dsimp [block,pure]; rw [pathTree_additive,hf,zero_mul]
  have hret' : block.orderedRetained pure=T.pathTree l := by dsimp [block,pure]; rw [orderedRetained_pathTree,hret]
  have hr (y : X) (w : List A) : |r y w|≤M*l := by
    apply (pathPay_bound q g hM hpay y (w.take l)).trans
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (List.length_take_le l w)) hM
  have hv (y : X) : (block.orderedRetained pure).value (r y)≤v*l+δ+charge y := by
    rw [hret']
    have hv := hvalue y
    rw [← T.pathTree_total] at hv
    apply le_of_eq_of_le _ hv
    apply (T.pathTree l).value_congr_allLeaves
    exact (T.pathTree l).allLeaves_imp (T.pathTree_length l) (fun w hw => by
      dsimp [r]
      rw [List.take_of_length_le hw.le])
  have hs (w : List A) : 0≤s w := by dsimp [s,shortBlock]; split <;> norm_num
  have hshort' : (block.orderedRetained pure).cooperate s≤η := by rw [hret']; exact hshort
  choose Q hQ using fun y : X => block.correctedBlock_response pure (r y) s hκ hgap' hf' (hr y)
    hs hshort' (v*l) δ (charge y) L hL (hv y)
  let pay := fun y => correctedBlock pure (r y) s (v*l) δ (charge y) (κ-2*(M*l)) L η
  have hQ' (y : X) : (block.responseTree pure (Q y) false).value (pay y)≤0 := hQ y _ le_rfl
  let response := block.blockResponse q pure Q B x
  have hresp : response.value (historySum q pay x)≤0 := block.blockResponse_nonpos q pure Q pay hQ' B x
  have hle := tree.total_le_blockResponse q (fun y b => g y b+f b) l B pure Q x
  let C₀ := (v*l+δ+2*(M*l)*θ+L*η)*B
  apply hle.trans
  apply le_trans (b := response.value (fun w => historySum q pay x w+C₀))
  · apply response.value_le_allLeaves
    apply response.allLeaves_imp (block.blockResponse_lengths q pure Q l B x (tree.pathTree_length l))
    intro w hw
    let z := blockStarts q x w
    let F := fun i => blockAt w i
    let I := fun i => if (F i).2 then (1:ℝ) else 0
    let J := fun i => if (F i).2 then 0 else s (F i).1
    have hIJ (i : ℕ) : slowCount (fun i => (F i).2=true ∨ ((F i).1.map height).sum<a*l) i=I i+J i := by
      dsimp [slowCount,I,J,s,shortBlock]
      by_cases hf : (F i).2=true <;> simp [hf]
    have hrec := hrecord w hw.1 hw.2
    simp_rw [← show z=blockStarts q x w by rfl,← show F=blockAt w by rfl,hIJ,Finset.sum_add_distrib] at hrec
    have hI (i : ℕ) : 0≤I i := by dsimp [I]; split <;> norm_num
    have hsumI := Finset.sum_nonneg (s:=Finset.range B) (fun i _ => hI i)
    have hp (i : ℕ) (hi : i∈Finset.range B) :
        pathPay q (fun y b=>g y b+f b) (z i) (F i).1=
          pay (z i) (F i)+(v*l+δ+L*η)+charge (z i)-(κ-2*(M*l))*I i-L*J i := by
      have hlen := blockAt_length_eq w hw.2 i (by rw [hw.1]; exact Finset.mem_range.mp hi)
      rw [pathPay_add]
      have he : r (z i) (F i).1=pathPay q g (z i) (F i).1 := by
        dsimp [r,F]
        rw [List.take_of_length_le hlen.le]
      dsimp [pay,correctedBlock]
      rw [he]
      by_cases hf : (F i).2=true <;> simp [hf,I,J,pure] <;> ring
    have hsum := Finset.sum_congr rfl hp
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum,← Finset.mul_sum] at hsum
    have hJ : (∑ i∈Finset.range B,L*J i)=L*∑ i∈Finset.range B,J i := by rw [Finset.mul_sum]
    rw [hJ] at hsum
    simp only [slowCount] at hrec
    rw [historySum_indices,historySum_indices,hw.1]
    change (∑ i∈Finset.range B,pathPay q (fun y b=>g y b+f b) (z i) (F i).1)≤
      (∑ i∈Finset.range B,pay (z i) (F i))+C₀
    have hrec' := mul_le_mul_of_nonneg_left hrec hR
    have hpen := mul_le_mul_of_nonneg_right hcharge hsumI
    dsimp [L] at *
    dsimp [C₀,L]
    nlinarith only [hsum,hrec',hpen]
  · rw [response.value_add_const]
    dsimp [C₀,L] at *
    linarith only [hresp]

end TurnTree
end
end FiniteRange.Games
