import PEqualNP.Research.L_meta_8101.L_meta_8101_EightAvoids
import PEqualNP.Research.L_meta_8101.L_meta_8101_EightModel
namespace Cached8101.EightSquare
open SixCore (core coreMem NoSingle)

structure Indexing (K : Candidate) (f : V → OperandId 20) where
  E : Bool → Fin 8 ↪ V
  vertices : ∀ d w, w ∈ core K.A K.B (!d) ↔ ∃ i, E d i = w
  matched : ∀ d a, f (E d (tag a)) = f (E (!d) (tag a))
  tagged : ∀ d a, E d (tag a) ∈ Cached8101.tagged f (!d)

def model (K : Candidate) (f : V → OperandId 20) (ix : Indexing K f) : Model :=
  ⟨fun p l => plane.Adj (ix.E false p) (ix.E true l),
   fun d p r => ix.E d p ∈ vertices K.A K.B (f (ix.E (!d) (extra r)))⟩

theorem actualInc (K : Candidate) (f : V → OperandId 20) (ix : Indexing K f) (d) (p y : Fin 8) :
    inc (model K f ix) d p y ↔ plane.Adj (ix.E d p) (ix.E (!d) y) := by
  cases d
  · rfl
  · exact plane.adj_comm (ix.E false y) (ix.E true p)

theorem tagSupply (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) (ix : Indexing K f) (d t a) (ta : t ≠ tag a) :
    inc (model K f ix) d t (tag a) ∨ ∃ r, via (model K f ix) d t a r := by
  classical
  let c := !d
  let P := ix.E d
  let L := ix.E (!d)
  have row (i) : color (P i) = c ∧ NoSingle K.A K.B (P i) :=
    coreMem.mp ((ix.vertices d _).mpr ⟨i,rfl⟩)
  have col (i) : color (L i) = !c ∧ NoSingle K.A K.B (L i) :=
    coreMem.mp ((ix.vertices (!d) _).mpr ⟨i,rfl⟩)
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
  let v := P (tag a)
  have cv : color v = c := (row _).1
  have vt : v ∈ nearCover (P t) :=
    mem_nearCover.mpr (.inl ⟨cv.trans (row t).1.symm,P.injective.ne ta.symm⟩)
  obtain ⟨s,sh,ok⟩ := mem_realized K.covers (nearCovers _) (nearMinimal _) vt
  have hit : v ∈ vertices K.A K.B s := mem_positions.mp sh
  have absent : P t ∉ vertices K.A K.B s := by
    intro h
    have z := mem_nearCover.mp (ok h)
    simp at z
  have adjacent {i : Fin 8} (h : L i ∈ vertices K.A K.B s) : inc (model K f ix) d t i := by
    have z := mem_nearCover.mp (ok h)
    apply (actualInc ..).mpr
    exact z.resolve_left (fun e => negFlip c ((col i).1.symm.trans (e.1.trans (row t).1)))
  by_cases own : s = f v
  · left
    exact adjacent ((own.trans (ix.matched d a)).symm ▸ (ho (L (tag a))).1)
  have member : s ∈ U := by
    by_contra no
    rcases outside s no with e|e
    · exact absent (e ▸ inJ t)
    · exact avoidK (tag a) (e ▸ hit)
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
  obtain ⟨y,ly⟩ := (ix.vertices (!d) w).mp (coreMem.mpr ⟨wc,hn⟩)
  have ey : f (L y) = s := (congrArg f ly).trans ws
  by_cases small : y.val < 4
  · let b : Fin 4 := ⟨y.val,small⟩
    have yb : tag b = y := rfl
    have bs : f (P (tag b)) = s := (ix.matched d b).trans ((congrArg (fun i => f (L i)) yb).trans ey)
    have eq := (ho (P (tag b))).2 v (bs ▸ hit) (cv.trans (row _).1.symm)
    exact (own (bs.symm.trans (congrArg f eq.symm))).elim
  · let r : Fin 4 := ⟨y.val-4,by omega⟩
    have yr : extra r = y := Fin.ext (by change 4 + (y.val - 4) = y.val; omega)
    have fr : f (L (extra r)) = s := (congrArg (fun i => f (L i)) yr).trans ey
    have hit' : via (model K f ix) d t a r := by
      refine ⟨?_,?_,adjacent (fr ▸ (ho _).1)⟩
      · change v ∈ vertices K.A K.B (f (L (extra r)))
        rwa [fr]
      · change P t ∉ vertices K.A K.B (f (L (extra r)))
        rwa [fr]
    exact Or.inr ⟨r,hit'⟩

theorem coreRules (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) (ix : Indexing K f) (sizes : ∀ c,(core K.A K.B c).card = 8) :
    Rules (model K f ix) := by
  classical
  let E := ix.E
  have member (d : Bool) (i : Fin 8) : E d i ∈ core K.A K.B (!d) := (ix.vertices d _).mpr ⟨i,rfl⟩
  have colorE (d i) := (coreMem.mp (member d i)).1
  have opposite (d : Bool) (i : Fin 8) : color (E (!d) i) ≠ (!d) := by
    rw [colorE]; exact negFlip _
  have located (d : Bool) (p y : Fin 8) (hy : E (!d) y ∈ vertices K.A K.B (f (E d p))) :
      ∃ r, good (model K f ix) d p y r := by
    obtain ⟨w,hw,wy,wp,rest⟩ := localizedBackupAvoids K ho pref four (member d p)
      (by rw [sizes]; decide) hy (opposite d y)
    obtain ⟨j,ej⟩ := (ix.vertices (!d) w).mp (Finset.mem_sdiff.mp hw).1
    have nj : ¬j.val < 4 := by
      intro small
      let a : Fin 4 := ⟨j.val,small⟩
      have ja : tag a = j := rfl
      exact (Finset.mem_sdiff.mp hw).2 (((congrArg (E (!d)) ja).trans ej) ▸ ix.tagged (!d) a)
    let r : Fin 4 := ⟨j.val-4,by omega⟩
    have jr : extra r = j := Fin.ext (by change 4 + (j.val-4) = j.val; omega)
    have er : E (!d) (extra r) = w := (congrArg (E (!d)) jr).trans ej
    refine ⟨r,?_,?_,?_⟩
    · change E d p ∈ vertices K.A K.B (f (E (!d) (extra r)))
      rwa [er]
    · exact fun eq => wy (er.symm.trans (congrArg (E (!d)) eq))
    · intro t ne ht
      apply (actualInc ..).mpr
      change E d t ∈ vertices K.A K.B (f (E (!d) (extra r))) at ht
      exact rest _ (er ▸ ht) (colorE d t) ((E d).injective.ne ne)
  constructor
  · intro p q l k pq lk
    by_contra! rect
    obtain ⟨pl,pk,ql,qk⟩ := rect
    apply lk
    apply (E true).injective
    apply Finset.card_le_one.mp (commonSmall (E false p) (E false q) ((E false).injective.ne pq))
    · exact Finset.mem_inter.mpr ⟨near_mem.mpr pl,near_mem.mpr ql⟩
    · exact Finset.mem_inter.mpr ⟨near_mem.mpr pk,near_mem.mpr qk⟩
  · intro d t
    obtain ⟨y,hy,ny⟩ := otherOnOwned ho (member d t)
    obtain ⟨w,hw,_,hit,_⟩ := localizedBackupAvoids K ho pref four (member d t)
      (by rw [sizes]; decide) hy ny
    obtain ⟨j,ej⟩ := (ix.vertices (!d) w).mp (Finset.mem_sdiff.mp hw).1
    have nj : ¬j.val < 4 := by
      intro small
      let a : Fin 4 := ⟨j.val,small⟩
      have ja : tag a = j := rfl
      exact (Finset.mem_sdiff.mp hw).2 (((congrArg (E (!d)) ja).trans ej) ▸ ix.tagged (!d) a)
    let r : Fin 4 := ⟨j.val-4,by omega⟩
    have jr : extra r = j := Fin.ext (by change 4 + (j.val-4) = j.val; omega)
    refine ⟨r,?_⟩
    change E d t ∈ vertices K.A K.B (f (E (!d) (extra r)))
    rwa [jr,ej]
  · exact tagSupply K ho pref four ix
  · intro d a
    exact located d _ _ ((ix.matched d a) ▸ (ho _).1)
  · intro d i y h
    apply located
    simpa [model,E] using h

end Cached8101.EightSquare
#print axioms Cached8101.EightSquare.coreRules
