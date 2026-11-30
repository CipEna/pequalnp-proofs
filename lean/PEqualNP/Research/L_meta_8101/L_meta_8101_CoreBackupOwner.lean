import PEqualNP.Research.L_meta_8101.L_meta_8101_SixBoundaryCheckpoint

namespace Cached8101
open SixCore (core coreMem NoSingle taggedInCore)

theorem otherOnOwned {n} {A B : Fin n → Finset V} {f : V → OperandId n}
    (ho : ∀ v, Owns A B v (f v)) {p c} (hp : p ∈ core A B c) :
    ∃ l ∈ vertices A B (f p), color l ≠ c := by
  classical
  by_contra! same
  apply (coreMem.mp hp).2
  refine ⟨f p, Finset.Subset.antisymm ?_ (by simpa using (ho p).1)⟩
  intro q hq
  exact Finset.mem_singleton.mpr ((ho p).2 q hq ((same q hq).trans (coreMem.mp hp).1.symm))

/-- A vertex in its owned operand forces a backup owned by an unpaired vertex
of the other color. Every other client of that backup is incident with the
specified vertex. -/
theorem localizedCoreBackup (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) {c p y} (hp : p ∈ core K.A K.B c)
    (large : 7 ≤ (core K.A K.B c).card) (hy : y ∈ vertices K.A K.B (f p)) (yc : color y ≠ c) :
    ∃ w ∈ core K.A K.B (!c) \ tagged f (!c), p ∈ vertices K.A K.B (f w) ∧
      ∀ t ∈ vertices K.A K.B (f w), color t = c → t ≠ p → plane.Adj t y := by
  classical
  have cp := (coreMem.mp hp).1
  obtain ⟨s,ps,dis,loc⟩ := backup K.disjoint K.width K.covers p {y} (by simpa [cp] using yc)
  have hit := mem_positions.mp ps
  have nf : s ≠ f p := fun eq => Finset.disjoint_left.mp dis (eq ▸ hy) (Finset.mem_singleton_self _)
  have localize {t} (ht : t ∈ vertices K.A K.B s) (ct : color t = c) (nt : t ≠ p) :
      plane.Adj t y := by simpa using loc t ht (ct.trans cp.symm) nt
  let U := ownerSides f true ∪ ownerSides f false
  have count : U.card + (paired f).card = 42 := by
    simpa [U,paired,ownerCount ho] using Finset.card_union_add_card_inter (ownerSides f true) (ownerSides f false)
  have ft : Fintype.card (OperandId 20) = 40 := by decide
  have space : U.card + 2 = Fintype.card (OperandId 20) := by omega
  have out {i : OperandId 20} (h : ∀ v, f v ≠ i) : i ∉ U := by
    rintro hs
    rcases Finset.mem_union.mp hs with hh|hh <;> obtain ⟨v,_,ev⟩ := Finset.mem_image.mp hh <;> exact h v ev
  have tags := (taggedCount ho (!c)).trans four
  obtain ⟨l,ltag⟩ := Finset.card_pos.mp (show 0 < (tagged f (!c)).card by omega)
  have hl := taggedInCore ho pref (!c) ltag
  obtain ⟨j,pj,_,ju⟩ := unusedPure K.covers ho (coreMem.mp hp).2
  obtain ⟨k,_,kpure,ku⟩ := unusedPure K.covers ho (coreMem.mp hl).2
  have nk {v} (cv : color v = c) : v ∉ vertices K.A K.B k := fun h =>
    negFlip c ((coreMem.mp hl).1.symm.trans ((mem_sameColor.mp (kpure h)).symm.trans cv))
  have outside := outsideTwo space (out ju) (out ku) (fun eq => nk cp (eq ▸ pj))
  have member : s ∈ U := by
    by_contra no
    have sj := (outside s no).resolve_right (fun eq => nk cp (eq ▸ hit))
    have sub : (core K.A K.B c).erase p ⊆ near y := by
      intro t ht
      obtain ⟨tp,ht⟩ := Finset.mem_erase.mp ht
      obtain ⟨i,hi,_,iu⟩ := unusedPure K.covers ho (coreMem.mp ht).2
      have ij := (outside i (out iu)).resolve_right (fun eq => nk (coreMem.mp ht).1 (eq ▸ hi))
      exact near_mem.mpr (localize ((ij.trans sj.symm) ▸ hi) (coreMem.mp ht).1 tp).symm
    have card := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem hp,nearFive] at card
    omega
  obtain ⟨w,ws⟩ : ∃ w, f w = s := by
    rcases Finset.mem_union.mp member with h|h <;> obtain ⟨w,_,ev⟩ := Finset.mem_image.mp h <;> exact ⟨w,ev⟩
  have pw : p ≠ w := fun e => nf (ws.symm.trans (congrArg f e.symm))
  have wc : color w = !c := by
    have ne : c ≠ color w := fun e => pw ((ho w).2 p (ws ▸ hit) (cp.trans e))
    revert ne; cases c <;> cases color w <;> decide
  have hn : NoSingle K.A K.B w := fun h => pw (Finset.mem_singleton.mp ((pref w h) ▸ (ws ▸ hit)))
  have nt : w ∉ tagged f (!c) := by
    intro hw
    obtain ⟨q,hq,eq⟩ := tagPerColor (Finset.mem_filter.mp hw).2 c
    have pq := (ho q).2 p ((eq.trans ws) ▸ hit) (cp.trans (mem_sameColor.mp hq).symm)
    exact nf ((eq.trans ws).symm.trans (congrArg f pq.symm))
  refine ⟨w,Finset.mem_sdiff.mpr ⟨coreMem.mpr ⟨wc,hn⟩,nt⟩,ws ▸ hit,?_⟩
  intro t ht ct tp
  exact localize (ws ▸ ht) ct tp

end Cached8101
#print axioms Cached8101.localizedCoreBackup
