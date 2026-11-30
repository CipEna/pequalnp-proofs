import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveSquareModel
import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveSquareLayout
namespace Cached8101.FiveSquare
open SixCore (core coreMem taggedInCore taggedEquiv)
open SixReverse (blocks blocksLeft blocksRight)

structure Index (K : Candidate) (f : V → OperandId 20) (c : Bool) where
  v : Bool → Fin 7 ↪ V
  inside : ∀ d p, v d p ∈ core K.A K.B (side c d)
  pairedAt : ∀ d i, f (v d (tag i)) = f (v (!d) (tag i))
  covers : ∀ d w, w ∈ core K.A K.B (side c d) \ tagged f (side c d) → ∃ i, v d (extra i) = w

theorem sevenCannotFitWithoutOne (v : Fin 7 ↪ V) (p : Fin 7) (y : V)
    (nearby : ∀ q, q ≠ p → plane.Adj (v q) y) : False := by
  let S := (Finset.univ : Finset (Fin 7)).erase p
  have sub : S.image v ⊆ near y := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    exact near_mem.mpr (nearby q (Finset.mem_erase.mp hq).1).symm
  have b := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ v.injective,nearFive] at b
  simp [S] at b

theorem indexImpossible (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (sx : Signs K f c) (ix : Index K f c) : False := by
  classical
  let v := ix.v
  let sign (d : Bool) (r : Fin 4) := if r = 0 then sx.J d else if r = 1 then sx.H
    else if r = 2 then f (v (!d) (extra 0)) else f (v (!d) (extra 1))
  have own (d) (i : Fin 2) : sign d (owned i) = f (v (!d) (extra i)) := by fin_cases i <;> rfl
  let mem (d : Bool) (p : Fin 7) (r : Fin 4) := v d p ∈ vertices K.A K.B (sign d r)
  let loc (d : Bool) (p y : Fin 7) (r : Fin 4) := mem d p r ∧
    v (!d) y ∉ vertices K.A K.B (sign d r) ∧
    ∀ q, q ≠ p → mem d q r → plane.Adj (v d q) (v (!d) y)
  let m : Model := ⟨fun p y => plane.Adj (v false p) (v true y),mem,loc⟩
  have col (d p) : color (v d p) = side c d := (coreMem.mp (ix.inside d p)).1
  have mixed (d : Bool) (p y : Fin 7) (hy : mem (!d) y 1) : mem d p 0 := by
    change v d p ∈ vertices K.A K.B (sx.J d)
    rcases sx.pure d _ (ix.inside d p) with already | ⟨s,sp,eq,_⟩
    · exact already
    · have hh : v (!d) y ∈ vertices K.A K.B s := eq ▸ hy
      have bad := mem_sameColor.mp ((Finset.mem_filter.mp sp).2.2 hh)
      exact (negFlip (side c d) (by rw [← flipSide c d,← col (!d) y]; exact bad)).elim
  have supply (d : Bool) (p y : Fin 7) (target : v (!d) y ∈ vertices K.A K.B (f (v d p))) :
      ∃ r, loc d p y r := by
    have opp : color (v (!d) y) ≠ color (v d p) := by rw [col,col,flipSide]; exact negFlip _
    obtain ⟨s,sp,dis,localize⟩ := backup K.disjoint K.width K.covers (v d p) {v (!d) y} (by simpa using opp)
    have ps := mem_positions.mp sp
    have avoids := Finset.disjoint_left.mp dis
    have absent : v (!d) y ∉ vertices K.A K.B s := fun h => avoids h (Finset.mem_singleton_self _)
    have nf : s ≠ f (v d p) := fun e => absent (e ▸ target)
    have dst := backupSignDestination K ho pref (col d p) ps nf
    obtain ⟨r,eq⟩ : ∃ r, s = sign d r := by
      rcases Finset.mem_union.mp dst with un|us
      · rcases sx.free d s un with j|h
        · exact ⟨0,j⟩
        · exact ⟨1,h⟩
      · obtain ⟨w,ws,eq⟩ := Finset.mem_image.mp us
        rw [← flipSide] at ws
        obtain ⟨i,iw⟩ := ix.covers (!d) w ws
        exact ⟨owned i,by rw [own,show v (!d) (extra i) = w from iw,eq]⟩
    refine ⟨r,?_,eq ▸ absent,?_⟩
    · change v d p ∈ vertices K.A K.B (sign d r)
      exact eq ▸ ps
    · intro q qp hit
      have qs : v d q ∈ vertices K.A K.B s := eq ▸ hit
      obtain ⟨z,zh,adj⟩ := localize (v d q) qs ((col d q).trans (col d p).symm) ((v d).injective.ne qp)
      exact (Finset.mem_singleton.mp zh) ▸ adj
  apply noModel m
  constructor
  · intro p q x y pq xy
    by_contra! bad
    obtain ⟨px,py,qx,qy⟩ := bad
    exact xy ((v true).injective (Finset.card_le_one.mp (commonSmall _ _ ((v false).injective.ne pq))
      _ (Finset.mem_inter.mpr ⟨near_mem.mpr px,near_mem.mpr qx⟩)
      _ (Finset.mem_inter.mpr ⟨near_mem.mpr py,near_mem.mpr qy⟩)))
  · intro d p
    rcases sx.pure d _ (ix.inside d p) with j|⟨_,_,_,h⟩
    · exact .inl j
    · exact .inr h
  · exact fun p => sx.full _ (ix.inside false p)
  · exact mixed
  · intro d i
    apply supply
    change v (!d) (tag i) ∈ vertices K.A K.B (f (ix.v d (tag i)))
    rw [ix.pairedAt d i]
    exact (ho _).1
  · intro d i y hit
    apply supply
    change v (!d) y ∈ vertices K.A K.B (sign (!d) (owned i)) at hit
    simpa only [own,Bool.not_not] using hit
  · exact fun _ _ _ _ l => l.1
  · exact fun _ _ _ l => l.2.1
  · intro d p i l
    apply l.2.1
    rw [own]
    exact (ho _).1
  · intro d p y r q qp l mq
    have a := l.2.2 q qp mq
    cases d
    · exact a
    · exact a.symm
  · intro p y l
    exact sevenCannotFitWithoutOne (v false) p _ (fun q qp => l.2.2 q qp (sx.full _ (ix.inside false q)))
  · intro p y q l h
    exact sevenCannotFitWithoutOne (v true) p _ (fun u up => l.2.2 u up (mixed true u q h))

theorem noFiveSevenSquare (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (sizes : ∀ c, (core K.A K.B c).card = 7) : False := by
  classical
  obtain ⟨c,⟨sx⟩⟩ := hasSigns K ho pref five
  have count (d) := (taggedCount ho d).trans five
  let first := ((tagged f c).orderIsoOfFin (count c)).toEquiv
  let second := first.trans ((taggedEquiv ho c).trans (taggedEquiv ho (!c)).symm)
  let a (d : Bool) : Fin 5 ≃ ↥(tagged f (side c d)) := by
    cases d
    · exact first
    · exact second
  let rest (d : Bool) := core K.A K.B (side c d) \ tagged f (side c d)
  have sub (d) := taggedInCore ho pref (side c d)
  have card (d) : (rest d).card = 2 := by
    dsimp only [rest]
    rw [Finset.card_sdiff_of_subset (sub d),sizes,count]
  let b (d : Bool) := ((rest d).orderIsoOfFin (card d)).toEquiv
  let E (d : Bool) := blocks (sub d) (a d) (b d)
  let v (d : Bool) := (E d).toEmbedding.trans (Function.Embedding.subtype _)
  have fst (d i) : v d (tag i) = (a d i).val := blocksLeft ..
  have lst (d i) : v d (extra i) = (b d i).val := blocksRight ..
  have matched (i : Fin 5) : f (a true i).val = f (a false i).val :=
    congrArg Subtype.val ((taggedEquiv ho (!c)).apply_symm_apply ((taggedEquiv ho c) (first i)))
  apply indexImpossible K ho pref sx
  refine ⟨v,fun d i => (E d i).property,?_,?_⟩
  · intro d i
    rw [fst,fst]
    cases d
    · exact (matched i).symm
    · exact matched i
  · intro d w hw
    let z : ↥(rest d) := ⟨w,hw⟩
    refine ⟨(b d).symm z,?_⟩
    rw [lst,(b d).apply_symm_apply]
end Cached8101.FiveSquare
#print axioms Cached8101.FiveSquare.noFiveSevenSquare
