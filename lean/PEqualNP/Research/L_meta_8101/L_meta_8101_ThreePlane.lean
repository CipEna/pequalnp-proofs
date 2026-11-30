import PEqualNP.Research.L_meta_8101.L_meta_8101_CoreBackupOwner
import PEqualNP.Research.L_meta_8101.L_meta_8101_ThreeSymmetry
import PEqualNP.Research.L_meta_8101.L_meta_8101_ThreeFixed

namespace Cached8101.ThreeBackup

open SixCore (core coreMem NoSingle)

structure Indexing {n} (A B : Fin n → Finset V) (f : V → OperandId n) (c : Bool) where
  P : Fin 8 ↪ V
  L : Fin 7 ↪ V
  row : ∀ v, P v ∈ core A B c
  col : ∀ w, w ∈ core A B (!c) ↔ ∃ i, L i = w
  columnTag : ∀ a, L (tagL a) ∈ tagged f (!c)
  matched : ∀ a, f (P (tagP a)) = f (L (tagL a))

theorem impossibleIndexing (K : Candidate)
    {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) {c : Bool} (large : 8 ≤ (core K.A K.B c).card)
    (ix : Indexing K.A K.B f c) : False := by
  classical
  let P := ix.P
  let L := ix.L
  have row (i) : color (P i) = c ∧ NoSingle K.A K.B (P i) := coreMem.mp (ix.row i)
  have col (i) : color (L i) = !c ∧ NoSingle K.A K.B (L i) :=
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
  obtain ⟨j,pj,jpure,ju⟩ := unusedPure K.covers ho (row 0).2
  obtain ⟨k,_,kpure,ku⟩ := unusedPure K.covers ho (col 0).2
  have avoidK (i) : P i ∉ vertices K.A K.B k := by
    intro h
    exact negFlip c ((col 0).1.symm.trans ((mem_sameColor.mp (kpure h)).symm.trans (row i).1))
  have outside := outsideTwo space (out ju) (out ku) (fun e => avoidK 0 (e ▸ pj))
  have inJ (i) : P i ∈ vertices K.A K.B j := by
    obtain ⟨s,hit,_,su⟩ := unusedPure K.covers ho (row i).2
    exact ((outside s (out su)).resolve_right (fun e => avoidK i (e ▸ hit))) ▸ hit
  let m : Model := ⟨fun t y => plane.Adj (P t) (L y),
    fun t r => P t ∈ vertices K.A K.B (f (L (extra r)))⟩
  suffices h : Conditions m by
    obtain ⟨u,hu,h0,h1⟩ := align m h
    exact fixedConflict u hu h0 h1
  have chosen {w : V} (hw : w ∈ core K.A K.B (!c) \ tagged f (!c)) :
      ∃ r : Fin 3, L (extra r) = w := by
    obtain ⟨y,hy⟩ := (ix.col w).mp (Finset.mem_sdiff.mp hw).1
    by_cases sm : y.val < 4
    · let b : Fin 4 := ⟨y.val,sm⟩
      have eq : tagL b = y := rfl
      exact ((Finset.mem_sdiff.mp hw).2 (((congrArg L eq).trans hy) ▸ ix.columnTag b)).elim
    · refine ⟨⟨y.val-4,by omega⟩,?_⟩
      apply Eq.trans _ hy
      apply congrArg L
      exact Fin.ext (by change 4 + (y.val-4) = y.val; omega)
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
    let v := P (tagP a)
    have cv : color v = c := (row _).1
    have vt : v ∈ nearCover (P t) :=
      mem_nearCover.mpr (.inl ⟨cv.trans (row t).1.symm,P.injective.ne ta.symm⟩)
    obtain ⟨s,sh,ok⟩ := mem_realized K.covers (nearCovers _) (nearMinimal _) vt
    have hit : v ∈ vertices K.A K.B s := mem_positions.mp sh
    have absent : P t ∉ vertices K.A K.B s := by
      intro h
      have z := mem_nearCover.mp (ok h)
      simp at z
    have adjacent {i : Fin 7} (h : L i ∈ vertices K.A K.B s) : m.edge t i := by
      have z := mem_nearCover.mp (ok h)
      exact z.resolve_left (fun e => negFlip c ((col i).1.symm.trans (e.1.trans (row t).1)))
    by_cases own : s = f v
    · left
      exact adjacent ((own.trans (ix.matched a)).symm ▸ (ho (L (tagL a))).1)
    have member : s ∈ U := by
      by_contra no
      rcases outside s no with e|e
      · exact absent (e ▸ inJ t)
      · exact avoidK (tagP a) (e ▸ hit)
    have owner : ∃ w, f w = s := by
      rcases Finset.mem_union.mp member with h|h <;>
        obtain ⟨w,_,e⟩ := Finset.mem_image.mp h <;> exact ⟨w,e⟩
    obtain ⟨w,ws⟩ := owner
    have vw : v ≠ w := fun eq => own (ws.symm.trans (congrArg f eq.symm))
    have wc : color w = !c := by
      have neq : c ≠ color w := fun e => vw ((ho w).2 v (ws ▸ hit) (cv.trans e))
      revert neq
      cases c <;> cases color w <;> decide
    have hn : NoSingle K.A K.B w := fun has => vw (Finset.mem_singleton.mp ((pref w has) ▸ (ws ▸ hit)))
    obtain ⟨y,ly⟩ := (ix.col w).mp (coreMem.mpr ⟨wc,hn⟩)
    have ey : f (L y) = s := (congrArg f ly).trans ws
    by_cases small : y.val < 4
    · let b : Fin 4 := ⟨y.val,small⟩
      have yb : tagL b = y := rfl
      have bs : f (P (tagP b)) = s := (ix.matched b).trans ((congrArg (fun i => f (L i)) yb).trans ey)
      have eq := (ho (P (tagP b))).2 v (bs ▸ hit) (cv.trans (row _).1.symm)
      exact (own (bs.symm.trans (congrArg f eq.symm))).elim
    · let r : Fin 3 := ⟨y.val-4,by omega⟩
      have yr : extra r = y := Fin.ext (by change 4 + (y.val - 4) = y.val; omega)
      have fr : f (L (extra r)) = s := (congrArg (fun i => f (L i)) yr).trans ey
      have hit' : via m t a r := by
        refine ⟨?_,?_,adjacent (fr ▸ (ho _).1)⟩
        · change v ∈ vertices K.A K.B (f (L (extra r)))
          rwa [fr]
        · change P t ∉ vertices K.A K.B (f (L (extra r)))
          rwa [fr]
      exact Or.inr ⟨r,hit'⟩
  · intro a
    let p := P (tagP a)
    let l := L (tagL a)
    have n : color l ≠ c := fun eq => negFlip c ((col _).1.symm.trans eq)
    have fy : l ∈ vertices K.A K.B (f p) := (ix.matched a) ▸ (ho l).1
    obtain ⟨w,hw,pm,rest⟩ := localizedCoreBackup K ho pref four (ix.row (tagP a)) (by omega) fy n
    obtain ⟨r,er⟩ := chosen hw
    refine ⟨r,?_,?_⟩
    · change p ∈ vertices K.A K.B (f (L (extra r)))
      rwa [er]
    · intro t ne ht
      change P t ∈ vertices K.A K.B (f (L (extra r))) at ht
      rw [er] at ht
      exact rest (P t) ht (row _).1 (P.injective.ne ne)
  · intro t
    obtain ⟨y,hy,ny⟩ := otherOnOwned ho (ix.row t)
    obtain ⟨w,hw,hit,_⟩ := localizedCoreBackup K ho pref four (ix.row t) (by omega) hy ny
    obtain ⟨r,er⟩ := chosen hw
    refine ⟨r,?_⟩
    change P t ∈ vertices K.A K.B (f (L (extra r)))
    rwa [er]

end Cached8101.ThreeBackup
#print axioms Cached8101.ThreeBackup.impossibleIndexing
