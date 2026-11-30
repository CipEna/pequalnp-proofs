import PEqualNP.Research.L_meta_8101.L_meta_8101_AnchorModel
import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenBySevenCheckpoint

namespace Cached8101.SixAnchor

open SixCore (core coreMem NoSingle)

structure Indexing {n} (A B : Fin n → Finset V) (f : V → OperandId n) (c : Bool) where
  P : Fin 7 ↪ V
  L : Fin 6 ↪ V
  row : ∀ v, P v ∈ core A B c
  col : ∀ w, w ∈ core A B (!c) ↔ ∃ i, L i = w
  matched : ∀ a, f (P (ptag a)) = f (L (ltag a))

/-- With six opposite-color vertices without singletons, the only alternatives
to the four paired owners for a tagged vertex are the two unpaired owners. -/
theorem impossibleIndexing {A B : Fin 20 → Finset V} (hr : RepresentsCovers A B)
    {f : V → OperandId 20} (ho : ∀ v, Owns A B v (f v)) (pref : PrefersSingles A B f)
    (four : (paired f).card = 4) {c : Bool} (ix : Indexing A B f c) : False := by
  classical
  let P := ix.P
  let L := ix.L
  have row (i) : color (P i) = c ∧ NoSingle A B (P i) := coreMem.mp (ix.row i)
  have col (i) : color (L i) = !c ∧ NoSingle A B (L i) :=
    coreMem.mp ((ix.col _).mpr ⟨i,rfl⟩)
  let U := ownerSides f true ∪ ownerSides f false
  have ct : U.card + (paired f).card = 42 := by
    simpa [U,paired,ownerCount ho] using Finset.card_union_add_card_inter (ownerSides f true) (ownerSides f false)
  have ft : Fintype.card (OperandId 20) = 40 := by decide
  have space : U.card + 2 = Fintype.card (OperandId 20) := by omega
  have out {s : OperandId 20} (h : ∀ v, f v ≠ s) : s ∉ U := by
    intro hs
    rcases Finset.mem_union.mp hs with hh|hh <;>
      obtain ⟨v,_,ev⟩ := Finset.mem_image.mp hh <;> exact h v ev
  obtain ⟨j,pj,jpure,ju⟩ := unusedPure hr ho (row 0).2
  obtain ⟨k,_,kpure,ku⟩ := unusedPure hr ho (col 0).2
  have avoidK (i) : P i ∉ vertices A B k := by
    intro h
    exact negFlip c ((col 0).1.symm.trans ((mem_sameColor.mp (kpure h)).symm.trans (row i).1))
  have outside := outsideTwo space (out ju) (out ku) (fun e => avoidK 0 (e ▸ pj))
  have inJ (i) : P i ∈ vertices A B j := by
    obtain ⟨s,hit,_,su⟩ := unusedPure hr ho (row i).2
    exact ((outside s (out su)).resolve_right (fun e => avoidK i (e ▸ hit))) ▸ hit
  let m : Model := ⟨fun t y => plane.Adj (P t) (L y),
    fun t r => P t ∈ vertices A B (f (L (extra r)))⟩
  apply noModel m
  constructor
  · intro p q l b pq lb
    by_contra! rect
    obtain ⟨pl,pb,ql,qb⟩ := rect
    apply lb
    apply L.injective
    apply Finset.card_le_one.mp (commonSmall (P p) (P q) (P.injective.ne pq))
    · exact Finset.mem_inter.mpr ⟨near_mem.mpr pl,near_mem.mpr ql⟩
    · exact Finset.mem_inter.mpr ⟨near_mem.mpr pb,near_mem.mpr qb⟩
  · intro t a ta
    let v := P (ptag a)
    have cv : color v = c := (row _).1
    have vt : v ∈ nearCover (P t) :=
      mem_nearCover.mpr (.inl ⟨cv.trans (row t).1.symm,P.injective.ne ta.symm⟩)
    obtain ⟨s,sh,ok⟩ := mem_realized hr (nearCovers _) (nearMinimal _) vt
    have hit : v ∈ vertices A B s := mem_positions.mp sh
    have absent : P t ∉ vertices A B s := by
      intro h
      have z := mem_nearCover.mp (ok h)
      simp at z
    have adjacent {i : Fin 6} (h : L i ∈ vertices A B s) : m.edge t i := by
      have z := mem_nearCover.mp (ok h)
      exact z.resolve_left (fun e => negFlip c ((col i).1.symm.trans (e.1.trans (row t).1)))
    by_cases own : s = f v
    · left
      exact adjacent ((own.trans (ix.matched a)).symm ▸ (ho (L (ltag a))).1)
    have member : s ∈ U := by
      by_contra no
      rcases outside s no with e|e
      · exact absent (e ▸ inJ t)
      · exact avoidK (ptag a) (e ▸ hit)
    have owner : ∃ w, f w = s := by
      rcases Finset.mem_union.mp member with h|h <;>
        obtain ⟨w,_,e⟩ := Finset.mem_image.mp h <;> exact ⟨w,e⟩
    obtain ⟨w,ws⟩ := owner
    have vw : v ≠ w := fun eq => own (ws.symm.trans (congrArg f eq.symm))
    have wc : color w = !c := by
      have neq : c ≠ color w := fun e => vw ((ho w).2 v (ws ▸ hit) (cv.trans e))
      revert neq
      cases c <;> cases color w <;> decide
    have hn : NoSingle A B w := fun has => vw (Finset.mem_singleton.mp ((pref w has) ▸ (ws ▸ hit)))
    obtain ⟨y,ly⟩ := (ix.col w).mp (coreMem.mpr ⟨wc,hn⟩)
    have ey : f (L y) = s := (congrArg f ly).trans ws
    by_cases small : y.val < 4
    · let b : Fin 4 := ⟨y.val,small⟩
      have yb : ltag b = y := rfl
      have bs : f (P (ptag b)) = s := (ix.matched b).trans ((congrArg (fun i => f (L i)) yb).trans ey)
      have eq := (ho (P (ptag b))).2 v (bs ▸ hit) (cv.trans (row _).1.symm)
      exact (own (bs.symm.trans (congrArg f eq.symm))).elim
    · let r : Fin 2 := ⟨y.val-4,by omega⟩
      have yr : extra r = y := Fin.ext (by change 4 + (y.val - 4) = y.val; omega)
      have fr : f (L (extra r)) = s := (congrArg (fun i => f (L i)) yr).trans ey
      have hit' : backupHit m t a r := by
        refine ⟨?_,?_,adjacent (fr ▸ (ho _).1)⟩
        · change v ∈ vertices A B (f (L (extra r)))
          rwa [fr]
        · change P t ∉ vertices A B (f (L (extra r)))
          rwa [fr]
      right
      rcases (show ∀ u : Fin 2, u = 0 ∨ u = 1 by decide) r with h|h
      · exact Or.inl (h ▸ hit')
      · exact Or.inr (h ▸ hit')

end Cached8101.SixAnchor
#print axioms Cached8101.SixAnchor.impossibleIndexing
