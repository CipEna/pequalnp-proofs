import PEqualNP.Research.L_meta_8101.L_meta_8101_ReverseSixModel
import PEqualNP.Research.L_meta_8101.L_meta_8101_SixRepeatedTargets
namespace Cached8101.SixReverse
open SixCore (core coreMem taggedInCore taggedEquiv glue)

structure Index (K : Candidate) (f : V → OperandId 20) (c : Bool) where
  P : Fin 8 ↪ V
  L : Fin 6 ↪ V
  row : ∀ i, P i ∈ core K.A K.B c
  col : ∀ i, L i ∈ core K.A K.B (!c)
  pairedAt : ∀ y, f (P (firstRow y)) = f (L (firstCol y))
  repeated : ∀ y, ∃ r, L (firstCol (repeatTag y)) ∈ vertices K.A K.B (f (P (extraRow r)))

theorem indexImpossible (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) {c} (six : (core K.A K.B (!c)).card = 6) (ix : Index K f c) : False := by
  classical
  obtain ⟨k,pk,_⟩ := onePureOnSix K ho pref five six
  have count := freePartition K f c
  have total : (unusedSigns f).card + 2 = (paired f).card := sharedUnusedCount ho
  rw [pk,Finset.card_singleton] at count
  obtain ⟨a,b,_,free⟩ := Finset.card_eq_two.mp (show (freeFor K f c).card = 2 by omega)
  have tags := (taggedCount ho (!c)).trans five
  have diff := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
  obtain ⟨u,wu⟩ := Finset.card_eq_one.mp (show (core K.A K.B (!c) \ tagged f (!c)).card = 1 by omega)
  have sole : unpairedCoreSigns K f c = {f u} := by simp [unpairedCoreSigns,wu]
  let sign (r : Fin 3) : OperandId 20 := if r = 0 then a else if r = 1 then b else f u
  let edge (p : Fin 8) (y : Fin 6) := plane.Adj (ix.P p) (ix.L y)
  let mem (p : Fin 8) (r : Fin 3) := ix.P p ∈ vertices K.A K.B (sign r)
  let owns (p : Fin 8) (y : Fin 5) := ix.L (firstCol y) ∈ vertices K.A K.B (f (ix.P p))
  let loc (p : Fin 8) (y : Fin 5) (r : Fin 3) := mem p r ∧
    ∀ q, q ≠ p → mem q r → edge q (firstCol y)
  let m : Model := ⟨edge,mem,owns,loc⟩
  have supply (p : Fin 8) (y : Fin 5) (yp : owns p y) : ∃ r, loc p y r := by
    have pc := (coreMem.mp (ix.row p)).1
    have yc := (coreMem.mp (ix.col (firstCol y))).1
    have opp : color (ix.L (firstCol y)) ≠ color (ix.P p) := fun e => negFlip c (yc.symm.trans (e.trans pc))
    obtain ⟨s,sp,dis,localize⟩ := backup K.disjoint K.width K.covers (ix.P p) {ix.L (firstCol y)} (by simpa using opp)
    have ps := mem_positions.mp sp
    have nf : s ≠ f (ix.P p) := fun e => Finset.disjoint_left.mp dis (e ▸ yp) (Finset.mem_singleton_self _)
    have dst := backupSignDestination K ho pref pc ps nf
    rw [free,sole] at dst
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at dst
    obtain ⟨r,eq⟩ : ∃ r : Fin 3, s = sign r := by
      rcases dst with (ha | hb) | hu
      · exact ⟨0,by simpa [sign] using ha⟩
      · exact ⟨1,by simpa [sign] using hb⟩
      · exact ⟨2,by simpa [sign] using hu⟩
    refine ⟨r,?_,?_⟩
    · change ix.P p ∈ vertices K.A K.B (sign r)
      exact eq ▸ ps
    · intro q qp hit
      have qs : ix.P q ∈ vertices K.A K.B s := eq ▸ hit
      obtain ⟨z,zh,adj⟩ := localize (ix.P q) qs ((coreMem.mp (ix.row q)).1.trans pc.symm) (ix.P.injective.ne qp)
      change plane.Adj (ix.P q) (ix.L (firstCol y))
      exact (Finset.mem_singleton.mp zh) ▸ adj
  apply noModel m
  constructor
  · intro p q x y pq xy
    by_contra! bad
    obtain ⟨px,py,qx,qy⟩ := bad
    exact xy (ix.L.injective (Finset.card_le_one.mp (commonSmall _ _ (ix.P.injective.ne pq))
      _ (Finset.mem_inter.mpr ⟨near_mem.mpr px,near_mem.mpr qx⟩)
      _ (Finset.mem_inter.mpr ⟨near_mem.mpr py,near_mem.mpr qy⟩)))
  · intro p
    obtain ⟨s,_,sf,hit⟩ := corePureSign K ho (c := c) (p := ix.P p) (ix.row p)
    have ps := (Finset.mem_inter.mp hit).1
    rw [free,Finset.mem_insert,Finset.mem_singleton] at sf
    rcases sf with rfl|rfl
    · exact .inl (by simpa [m,mem,sign] using ps)
    · exact .inr (by simpa [m,mem,sign] using ps)
  · exact ix.repeated
  · intro y
    apply supply
    change ix.L (firstCol y) ∈ vertices K.A K.B (f (ix.P (firstRow y)))
    rw [ix.pairedAt y]
    exact (ho _).1
  · intro r y h
    exact supply _ y h
  · intro p y r h
    exact h.1
  · intro p y r q qp h
    exact h.2 q qp

/-- Concatenate two enumerations, retaining the precise values in both blocks. -/
noncomputable def blocks {m n : ℕ} {D T : Finset V} (sub : T ⊆ D) (a : Fin m ≃ ↥T) (b : Fin n ≃ ↥(D \ T)) :
    Fin (m+n) ≃ ↥D := finSumFinEquiv.symm.trans ((a.sumCongr b).trans (glue sub))

theorem blocksLeft {m n} {D T : Finset V} (sub : T ⊆ D) (a : Fin m ≃ ↥T) (b : Fin n ≃ ↥(D \ T)) (i : Fin m) :
    (blocks sub a b (Fin.castAdd n i)).val = (a i).val := by
  change (((a.sumCongr b).trans (glue sub)) (finSumFinEquiv.symm (Fin.castAdd n i))).val = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem blocksRight {m n} {D T : Finset V} (sub : T ⊆ D) (a : Fin m ≃ ↥T) (b : Fin n ≃ ↥(D \ T)) (i : Fin n) :
    (blocks sub a b (Fin.natAdd m i)).val = (b i).val := by
  change (((a.sumCongr b).trans (glue sub)) (finSumFinEquiv.symm (Fin.natAdd m i))).val = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem noSixAgainstEightOrMore (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) {c} (six : (core K.A K.B (!c)).card = 6)
    (large : 8 ≤ (core K.A K.B c).card) : False := by
  classical
  obtain ⟨T,ts,t3,W,ws,w3,dups⟩ := eightWitnesses K ho pref five six large
  have cnt (z) := (taggedCount ho z).trans five
  let small := core K.A K.B (!c)
  let big := tagged f c ∪ W
  have bsub : tagged f c ⊆ big := Finset.subset_union_left
  have bdiff : big \ tagged f c = W := by
    ext v
    constructor
    · intro hv
      obtain ⟨vb,vt⟩ := Finset.mem_sdiff.mp hv
      exact (Finset.mem_union.mp vb).resolve_left vt
    · intro vw
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ vw,(Finset.mem_sdiff.mp (ws vw)).2⟩
  let t := (T.orderIsoOfFin t3).toEquiv
  let t' := ((tagged f (!c) \ T).orderIsoOfFin (show _ = 2 by rw [Finset.card_sdiff_of_subset ts,cnt,t3])).toEquiv
  let lt := blocks ts t t'
  let pt := lt.trans ((taggedEquiv ho (!c)).trans (taggedEquiv ho c).symm)
  let other := ((big \ tagged f c).orderIsoOfFin (show _ = 3 by rw [bdiff,w3])).toEquiv
  let ssub := taggedInCore ho pref (!c)
  let last := ((small \ tagged f (!c)).orderIsoOfFin (show _ = 1 by rw [Finset.card_sdiff_of_subset ssub,six,cnt])).toEquiv
  let P := blocks bsub pt other
  let L := blocks ssub lt last
  apply indexImpossible K ho pref five six
  refine {
    P := P.toEmbedding.trans (Function.Embedding.subtype _)
    L := L.toEmbedding.trans (Function.Embedding.subtype _)
    row := ?_
    col := fun i => (L i).property
    pairedAt := ?_
    repeated := ?_
  }
  · intro i
    have hi := (P i).property
    rcases Finset.mem_union.mp hi with tag|w
    · exact taggedInCore ho pref c tag
    · exact (Finset.mem_sdiff.mp (ws w)).1
  · intro y
    change f (P (firstRow y)).val = f (L (firstCol y)).val
    rw [show (P (firstRow y)).val = (pt y).val from blocksLeft ..,
      show (L (firstCol y)).val = (lt y).val from blocksLeft ..]
    exact congrArg Subtype.val ((taggedEquiv ho c).apply_symm_apply ((taggedEquiv ho (!c)) (lt y)))
  · intro y
    obtain ⟨w,hw,yw⟩ := dups (t y).val (t y).property
    let z : ↥(big \ tagged f c) := ⟨w,bdiff ▸ hw⟩
    refine ⟨other.symm z,?_⟩
    change (L (firstCol (repeatTag y))).val ∈ vertices K.A K.B (f (P (extraRow (other.symm z))).val)
    rw [show (L (firstCol (repeatTag y))).val = (lt (repeatTag y)).val from blocksLeft ..,
      show (lt (repeatTag y)).val = (t y).val from blocksLeft ..,
      show (P (extraRow (other.symm z))).val = (other (other.symm z)).val from blocksRight ..,other.apply_symm_apply]
    exact yw

end Cached8101.SixReverse
#print axioms Cached8101.SixReverse.noSixAgainstEightOrMore
