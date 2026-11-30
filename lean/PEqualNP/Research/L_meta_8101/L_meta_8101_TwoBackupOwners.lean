import PEqualNP.Research.L_meta_8101.L_meta_8101_CoreBackupOwner
namespace Cached8101
open SixCore (core coreMem taggedInCore)

theorem twoBackupOwners (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) {c p} (hp : p ∈ core K.A K.B c) :
    ∃ X ⊆ core K.A K.B (!c) \ tagged f (!c), X.card ≤ 2 ∧
      ∀ q ∈ (core K.A K.B c).erase p,
        (∀ y ∈ vertices K.A K.B (f p), color y = (!c) → plane.Adj q y) ∨ q ∈ X.biUnion near := by
  classical
  have cp := (coreMem.mp hp).1
  let U := ownerSides f true ∪ ownerSides f false
  have count : U.card + (paired f).card = 42 := by
    simpa [U,paired,ownerCount ho] using Finset.card_union_add_card_inter (ownerSides f true) (ownerSides f false)
  have ft : Fintype.card (OperandId 20) = 40 := by decide
  have space : U.card + 2 = Fintype.card (OperandId 20) := by omega
  have out {i : OperandId 20} (h : ∀ v, f v ≠ i) : i ∉ U := by
    intro hs
    rcases Finset.mem_union.mp hs with hh|hh <;> obtain ⟨v,_,ev⟩ := Finset.mem_image.mp hh <;> exact h v ev
  have tags := (taggedCount ho (!c)).trans four
  obtain ⟨l,ltag⟩ := Finset.card_pos.mp (show 0 < (tagged f (!c)).card by omega)
  have hl := taggedInCore ho pref (!c) ltag
  obtain ⟨j,pj,_,ju⟩ := unusedPure K.covers ho (coreMem.mp hp).2
  obtain ⟨k,_,kpure,ku⟩ := unusedPure K.covers ho (coreMem.mp hl).2
  have nk {v} (cv : color v = c) : v ∉ vertices K.A K.B k := fun h =>
    negFlip c ((coreMem.mp hl).1.symm.trans ((mem_sameColor.mp (kpure h)).symm.trans cv))
  have outside := outsideTwo space (out ju) (out ku) (fun eq => nk cp (eq ▸ pj))
  have allJ {q} (hq : q ∈ core K.A K.B c) : q ∈ vertices K.A K.B j := by
    obtain ⟨i,hi,_,iu⟩ := unusedPure K.covers ho (coreMem.mp hq).2
    exact ((outside i (out iu)).resolve_right (fun e => nk (coreMem.mp hq).1 (e ▸ hi))) ▸ hi
  let B := ((positions K.A K.B p).erase j).erase (f p)
  have width : B.card ≤ 2 := by
    have e1 := Finset.card_erase_add_one (mem_positions.mpr pj)
    have e2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ju p,mem_positions.mpr (ho p).1⟩ :
      f p ∈ (positions K.A K.B p).erase j)
    change B.card + 1 = _ at e2
    have cap := positions_card K.disjoint K.width p
    omega
  have owner {i} (hi : i ∈ B) : ∃ w ∈ core K.A K.B (!c) \ tagged f (!c), f w = i := by
    obtain ⟨nf,hi⟩ := Finset.mem_erase.mp hi
    obtain ⟨nj,hit⟩ := Finset.mem_erase.mp hi
    have hmem := mem_positions.mp hit
    have u : i ∈ U := by
      by_contra no
      exact nk cp (((outside i no).resolve_left nj) ▸ hmem)
    obtain ⟨w,ws⟩ : ∃ w, f w = i := by
      rcases Finset.mem_union.mp u with h|h <;> obtain ⟨w,_,ev⟩ := Finset.mem_image.mp h <;> exact ⟨w,ev⟩
    have pw : p ≠ w := fun e => nf (ws.symm.trans (congrArg f e.symm))
    have wc : color w = !c := by
      have ne : c ≠ color w := fun e => pw ((ho w).2 p (ws ▸ hmem) (cp.trans e))
      revert ne; cases c <;> cases color w <;> decide
    have hn : SixCore.NoSingle K.A K.B w := fun h => pw (Finset.mem_singleton.mp ((pref w h) ▸ (ws ▸ hmem)))
    have nt : w ∉ tagged f (!c) := by
      intro hw
      obtain ⟨q,hq,eq⟩ := tagPerColor (Finset.mem_filter.mp hw).2 c
      have pq := (ho q).2 p ((eq.trans ws) ▸ hmem) (cp.trans (mem_sameColor.mp hq).symm)
      exact nf ((eq.trans ws).symm.trans (congrArg f pq.symm))
    exact ⟨w,Finset.mem_sdiff.mpr ⟨coreMem.mpr ⟨wc,hn⟩,nt⟩,ws⟩
  let g (i : B) := (owner i.property).choose
  let X := Finset.univ.image g
  have spec (i : B) : g i ∈ core K.A K.B (!c) \ tagged f (!c) ∧ f (g i) = i.val :=
    (owner i.property).choose_spec
  refine ⟨X,?_,?_,?_⟩
  · intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    exact (spec i).1
  · exact (Finset.card_image_le.trans_eq (by simp) : X.card ≤ B.card).trans width
  · intro q hq
    obtain ⟨qp,qd⟩ := Finset.mem_erase.mp hq
    have cq := (coreMem.mp qd).1
    have req : p ∈ nearCover q := mem_nearCover.mpr (.inl ⟨cp.trans cq.symm,qp.symm⟩)
    obtain ⟨s,hs,ok⟩ := mem_realized K.covers (nearCovers q) (nearMinimal q) req
    have adj {y} (hy : y ∈ vertices K.A K.B s) (yc : color y = !c) : plane.Adj q y :=
      (mem_nearCover.mp (ok hy)).resolve_left (fun h => negFlip c (yc.symm.trans (h.1.trans cq)))
    by_cases e : s = f p
    · left; exact fun y hy yc => adj (e ▸ hy) yc
    · have nj : s ≠ j := by
        intro eq
        have z := mem_nearCover.mp (ok (eq ▸ allJ qd)); simp at z
      let i : B := ⟨s,Finset.mem_erase.mpr ⟨e,Finset.mem_erase.mpr ⟨nj,hs⟩⟩⟩
      have gc := (coreMem.mp (Finset.mem_sdiff.mp (spec i).1).1).1
      have eqs : f (g i) = s := (spec i).2
      exact Or.inr (Finset.mem_biUnion.mpr ⟨g i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,
        near_mem.mpr (adj (eqs ▸ (ho (g i)).1) gc).symm⟩)

theorem broadOwnerExists (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) (c : Bool)
    (room : (core K.A K.B c \ tagged f c).card < (core K.A K.B (!c)).card)
    (large : 7 ≤ (core K.A K.B (!c)).card) :
    ∃ p ∈ core K.A K.B c \ tagged f c, ∃ l ∈ core K.A K.B (!c), ∃ m ∈ core K.A K.B (!c),
      l ≠ m ∧ l ∈ vertices K.A K.B (f p) ∧ m ∈ vertices K.A K.B (f p) := by
  classical
  let S := core K.A K.B c \ tagged f c
  let D := core K.A K.B (!c)
  have incoming (l : D) : ∃ w ∈ S, l.val ∈ vertices K.A K.B (f w) := by
    obtain ⟨y,hy,opp⟩ := otherOnOwned ho l.property
    obtain ⟨w,hw,hit,_⟩ := localizedCoreBackup K ho pref four l.property large hy opp
    exact ⟨w,by simpa [S] using hw,hit⟩
  let g (l : D) : S := ⟨(incoming l).choose,(incoming l).choose_spec.1⟩
  have attends (l : D) : l.val ∈ vertices K.A K.B (f (g l).val) := (incoming l).choose_spec.2
  obtain ⟨l,m,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simpa only [Fintype.card_coe] using room : Fintype.card ↥S < Fintype.card ↥D)
  exact ⟨(g l).val,(g l).property,l.val,l.property,m.val,m.property,fun h => ne (Subtype.ext h),
    attends l,eq ▸ attends m⟩
end Cached8101
#print axioms Cached8101.twoBackupOwners
#print axioms Cached8101.broadOwnerExists
