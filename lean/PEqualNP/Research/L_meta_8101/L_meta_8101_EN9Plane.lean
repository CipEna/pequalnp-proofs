import PEqualNP.Research.L_meta_8101.L_meta_8101_EN9Rules
import PEqualNP.Research.L_meta_8101.L_meta_8101_ExchangeUnpaired
import PEqualNP.Research.L_meta_8101.L_meta_8101_EightSquarePurity
import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveSharedAfterSevenSquare
namespace Cached8101.EN9
open SixCore (core coreMem taggedInCore taggedEquiv)
open SixReverse (blocks blocksLeft blocksRight)
open FiveSquare (side flipSide)

structure Layout (K : Candidate) (f : V → OperandId 20) (c : Bool) where
  J : Bool → OperandId 20
  H : OperandId 20
  free : ∀ d s, s ∈ freeFor K f (side c d) → s = J d ∨ s = H
  pure : ∀ d p, p ∈ core K.A K.B (side c d) →
    p ∈ vertices K.A K.B (J d) ∨ H ∈ pureSigns K f (side c d) ∧ p ∈ vertices K.A K.B H

  broad : core K.A K.B c ⊆ vertices K.A K.B (J false)
  missing : Disjoint (core K.A K.B c) (vertices K.A K.B H)
  omissions : Split.Omissions K f c

theorem layoutFor (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (c : Bool) (sizes : ∀ d, (core K.A K.B (side c d)).card = size d) : Nonempty (Layout K f c) := by
  classical
  obtain ⟨a,b,h,fr,br⟩ := Restricted.frames K ho pref five c
  let J (d : Bool) := if d then b else a
  have frame (d : Bool) : Restricted.Frame K f (side c d) (J d) h := by cases d; exact fr; exact br
  have miss := Restricted.smallCoreDisjoint K ho pref five fr br (sizes false) ((sizes true).ge.trans' (by decide : 9 ≤ size true))
  have broad := Restricted.broadOf K ho fr (fun _ pd _ => Finset.disjoint_left.mp miss pd)
  refine ⟨J,h,fun d => (frame d).free,?_,broad.broad,miss,Restricted.fullOmissionOfDisjoint K ho pref fr miss⟩
  intro d p pd
  obtain ⟨s,sp,sf,hit⟩ := corePureSign K ho pd
  exact ((frame d).free s sf).elim (fun e => .inl (e ▸ (Finset.mem_inter.mp hit).1))
    (fun e => .inr ⟨e ▸ sp,e ▸ (Finset.mem_inter.mp hit).1⟩)

structure Index (K : Candidate) (f : V → OperandId 20) (c : Bool) where
  v : Bool → Nat → V
  inside : ∀ d i, i < size d → v d i ∈ core K.A K.B (side c d)
  inj : ∀ d p q, p < size d → q < size d → v d p = v d q → p = q
  pair : ∀ d p, p < 5 → f (v d p) = f (v (!d) p)
  inExtra : ∀ d i, i < extras d → v d (5+i) ∈ extraOwners K f (side c d)
  allExtras : ∀ d w, w ∈ core K.A K.B (side c d) \ tagged f (side c d) →
    ∃ i < extras d, v d (5+i) = w

theorem makeIndex (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (c : Bool) (sizes : ∀ d, (core K.A K.B (side c d)).card = size d) :
    Nonempty (Index K f c) := by
  classical
  have count (d) := (taggedCount ho d).trans five
  let first := ((tagged f c).orderIsoOfFin (count c)).toEquiv
  let second := first.trans ((taggedEquiv ho c).trans (taggedEquiv ho (!c)).symm)
  let a (d : Bool) : Fin 5 ≃ ↥(tagged f (side c d)) := by
    cases d
    · exact first
    · exact second
  let rest (d : Bool) := core K.A K.B (side c d) \ tagged f (side c d)
  have sub (d) := taggedInCore ho pref (side c d)
  have card (d) : (rest d).card = extras d := by
    dsimp only [rest]
    rw [Finset.card_sdiff_of_subset (sub d),sizes,count]
    simp [size]
  let b (d : Bool) := ((rest d).orderIsoOfFin (card d)).toEquiv
  let E (d : Bool) := blocks (sub d) (a d) (b d)
  let v (d : Bool) (p : Nat) : V := if h : p < size d then (E d ⟨p,h⟩).val else 0
  have ev (d i) (hi : i < size d) : v d i = (E d ⟨i,hi⟩).val := by simp only [v, dif_pos hi]
  have fst (d) (p : Fin 5) : v d p.val = (a d p).val := by
    rw [ev d p.val (show p.val < size d by dsimp [size]; omega)]
    exact blocksLeft ..
  have lst (d) (i : Fin (extras d)) : v d (5+i.val) = (b d i).val := by
    rw [ev d (5+i.val) (show 5+i.val < size d by dsimp [size]; omega)]
    exact blocksRight ..
  have matched (i : Fin 5) : f (a true i).val = f (a false i).val :=
    congrArg Subtype.val ((taggedEquiv ho (!c)).apply_symm_apply ((taggedEquiv ho c) (first i)))
  refine ⟨v,?_,?_,?_,?_,?_⟩
  · intro d p hp
    rw [ev d p hp]
    exact (E d ⟨p,hp⟩).property
  · intro d p q hp hq eq
    rw [ev d p hp,ev d q hq] at eq
    exact congrArg Fin.val ((E d).injective (Subtype.ext eq))
  · intro d p hp
    let i : Fin 5 := ⟨p,hp⟩
    change f (v d i.val) = f (v (!d) i.val)
    rw [fst,fst]
    cases d
    · exact (matched i).symm
    · exact matched i
  · intro d i hi
    change v d (5+(⟨i,hi⟩ : Fin (extras d)).val) ∈ rest d
    rw [lst]; exact (b d ⟨i,hi⟩).property
  · intro d w hw
    let z : ↥(rest d) := ⟨w,hw⟩
    refine ⟨((b d).symm z).val,((b d).symm z).isLt,?_⟩
    rw [lst,(b d).apply_symm_apply]

theorem rulesFromIndex (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5) {c}
    (sizes : ∀ d, (core K.A K.B (side c d)).card = size d) (sx : Layout K f c) (ix : Index K f c) : ∃ m, Rules m := by
  classical
  let v := ix.v
  let sign (d : Bool) (r : Nat) := if r = 0 then sx.J d else if r = 1 then sx.H else f (v (!d) (r+3))
  have own (d) {r : Nat} (hr : 2 ≤ r) : sign d r = f (v (!d) (r+3)) := by simp [sign,show r ≠ 0 by omega,show r ≠ 1 by omega]
  let mem (d : Bool) (p r : Nat) := v d p ∈ vertices K.A K.B (sign d r)
  let loc (d : Bool) (p y r : Nat) := mem d p r ∧ v (!d) y ∉ vertices K.A K.B (sign d r) ∧
    ∀ q, q < size d → q ≠ p → mem d q r → plane.Adj (v d q) (v (!d) y)
  let m : Model := ⟨fun p y => plane.Adj (v false p) (v true y),mem,loc⟩
  have geom (d p y) : adj m d p y ↔ plane.Adj (v d p) (v (!d) y) := by
    cases d
    · exact Iff.rfl
    · exact ⟨fun a => a.symm, fun a => a.symm⟩
  have col (d p) (hp : p < size d) : color (v d p) = side c d := (coreMem.mp (ix.inside d p hp)).1
  have nearEq (d p q) (hp : p < size d) (hq : q < size d) (pq : p ≠ q) : v d p ≠ v d q :=
    fun eq => pq (ix.inj d p q hp hq eq)
  have mixed (d p y) (hp : p < size d) (hy : y < size (!d)) (hit : mem (!d) y 1) : mem d p 0 := by
    rcases sx.pure d _ (ix.inside d p hp) with hj|⟨hs,_⟩
    · exact hj
    · have wrong := mem_sameColor.mp ((Finset.mem_filter.mp hs).2.2 hit)
      exact (negFlip (side c d) (by rw [← flipSide c d,← col (!d) y hy]; exact wrong)).elim
  have dest {d p s} (hp : p < size d) (ps : v d p ∈ vertices K.A K.B s) (nf : s ≠ f (v d p)) :
      ∃ r < labels d, s = sign d r := by
    rcases Finset.mem_union.mp (backupSignDestination K ho pref (col d p hp) ps nf) with un|us
    · rcases sx.free d s un with eq|eq
      · exact ⟨0,by cases d <;> decide,eq⟩
      · exact ⟨1,by cases d <;> decide,eq⟩
    · obtain ⟨w,ws,fw⟩ := Finset.mem_image.mp us
      rw [← flipSide] at ws
      obtain ⟨i,hi,iw⟩ := ix.allExtras (!d) w ws
      refine ⟨2+i,by dsimp [labels]; omega,?_⟩
      rw [own d (by omega),show 2+i+3=5+i by omega,show v (!d) (5+i)=w from iw,fw]
  have supply (d p y) (hp : p < size d) (hy : y < size (!d)) (ownHit : v (!d) y ∈ vertices K.A K.B (f (v d p))) :
      ∃ r < labels d, loc d p y r := by
    have opp : color (v (!d) y) ≠ color (v d p) := by rw [col _ _ hy,col _ _ hp,flipSide]; exact negFlip _
    obtain ⟨s,sp,dis,localize⟩ := backup K.disjoint K.width K.covers (v d p) {v (!d) y} (by simpa using opp)
    have ps := mem_positions.mp sp
    have absent : v (!d) y ∉ vertices K.A K.B s := fun h => Finset.disjoint_left.mp dis h (Finset.mem_singleton_self _)
    obtain ⟨r,rb,eq⟩ := dest hp ps (fun e => absent (e ▸ ownHit))
    refine ⟨r,rb,?_,eq ▸ absent,?_⟩
    · change v d p ∈ vertices K.A K.B (sign d r)
      exact eq ▸ ps
    · intro q hq qp g
      have qs : v d q ∈ vertices K.A K.B s := eq ▸ g
      obtain ⟨z,zh,a⟩ := localize (v d q) qs ((col d q hq).trans (col d p hp).symm) (nearEq d q p hq hp qp)
      exact (Finset.mem_singleton.mp zh) ▸ a
  let C := core K.A K.B c
  have eqBack (p : Nat) : (backups m p).image (fun i => v true (5+i)) = backupsOf K f c (v false p) := by
    ext w
    constructor
    · rintro hw
      obtain ⟨i,im,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hi,hit⟩ := (memBack m p i).mp im
      refine Finset.mem_filter.mpr ⟨ix.inExtra true i hi,?_⟩
      change v false p ∈ vertices K.A K.B (sign false (2+i)) at hit
      simpa only [Bool.not_false,own false (show 2 ≤ 2+i by omega),show 2+i+3=5+i by omega] using hit
    · intro hw
      obtain ⟨wu,hit⟩ := Finset.mem_filter.mp hw
      obtain ⟨i,hi,eq⟩ := ix.allExtras true w wu
      refine Finset.mem_image.mpr ⟨i,(memBack m p i).mpr ⟨hi,?_⟩,eq⟩
      change v false p ∈ vertices K.A K.B (sign false (2+i))
      rwa [own false (by omega),show 2+i+3=5+i by omega,show v (!false) (5+i)=w from eq]
  have bc (p) : (backups m p).card = (backupsOf K f c (v false p)).card := by
    rw [← eqBack,Finset.card_image_of_injOn]
    intro i hi j hj same
    have ib := ((memBack m p i).mp hi).1
    have jb := ((memBack m p j).mp hj).1
    have z := ix.inj true (5+i) (5+j) (by dsimp [size]; omega) (by dsimp [size]; omega) same
    omega
  have n := sizes false
  change C.card = 8 at n
  have tc := (taggedCount ho c).trans five
  have clean : Restricted.Clean K f c C := ⟨Finset.Subset.rfl,sx.omissions,by rw [Finset.inter_eq_right.mpr (taggedInCore ho pref c),tc]; decide⟩
  refine ⟨m,?_⟩
  constructor
  · intro p q x y hp hq hx hy pq xy
    by_contra! bad
    obtain ⟨px,py,qx,qy⟩ := bad
    exact nearEq true x y hx hy xy (Finset.card_le_one.mp (commonSmall _ _ (nearEq false p q hp hq pq))
      _ (Finset.mem_inter.mpr ⟨near_mem.mpr px,near_mem.mpr qx⟩)
      _ (Finset.mem_inter.mpr ⟨near_mem.mpr py,near_mem.mpr qy⟩))
  · intro d p hp
    exact (sx.pure d _ (ix.inside d p hp)).imp_right And.right
  · exact mixed
  · intro d p hp
    apply supply d p p (by dsimp [size]; omega) (by dsimp [size]; omega)
    rw [show f (v d p) = f (v (!d) p) from ix.pair d p hp]
    exact (ho _).1
  · intro d i y hi hy h
    apply supply d (5+i) y (by dsimp [size]; omega) hy
    change v (!d) y ∈ vertices K.A K.B (sign (!d) (2+i)) at h
    simpa only [own (!d) (show 2 ≤ 2+i by omega),Bool.not_not,show 2+i+3=5+i by omega] using h
  · exact fun _ _ _ _ l => l.1
  · exact fun _ _ _ l => l.2.1
  · intro d p i hi l
    apply l.2.1
    rw [own d (by omega),show 2+i+3=5+i by omega]
    exact (ho _).1
  · exact fun d p y r q _ hq qp l g => (geom ..).mpr (l.2.2 q hq qp g)
  · intro d p y t hp ht l h
    let S := (Finset.range (size d)).erase p
    have sub : S.image (v d) ⊆ near (v (!d) y) := by
      intro x hx
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨qp,qb⟩ := Finset.mem_erase.mp hq
      have b := Finset.mem_range.mp qb
      exact near_mem.mpr (l.2.2 q b qp (mixed d q t b ht h)).symm
    have inj : Set.InjOn (v d) (↑S : Set Nat) := fun p pp q qq eq =>
      ix.inj d p q (Finset.mem_range.mp (Finset.mem_erase.mp pp).2) (Finset.mem_range.mp (Finset.mem_erase.mp qq).2) eq
    have card := Finset.card_le_card sub
    rw [Finset.card_image_of_injOn inj,nearFive] at card
    have sz : S.card = size d - 1 := by simp [S,Finset.card_erase_of_mem (Finset.mem_range.mpr hp)]
    have low : 7 ≤ size d := by cases d <;> decide
    omega
  · intro d p q hp hq qp
    have pb : p < size d := by dsimp [size]; omega
    have qc := col d q hq
    have pc := col d p pb
    have req : v d p ∈ nearCover (v d q) := mem_nearCover.mpr (.inl ⟨pc.trans qc.symm,nearEq d p q pb hq (Ne.symm qp)⟩)
    obtain ⟨s,sp,allowed⟩ := mem_realized K.covers (nearCovers _) (nearMinimal _) req
    have ps := mem_positions.mp sp
    have absent : v d q ∉ vertices K.A K.B s := by intro h; have b := mem_nearCover.mp (allowed h); simp at b
    have takes {t} (tb : t < size (!d)) (hit : v (!d) t ∈ vertices K.A K.B s) : adj m d q t := by
      apply (geom ..).mpr
      exact (mem_nearCover.mp (allowed hit)).resolve_left (fun h => negFlip (side c d)
        (by rw [← flipSide c d,← col (!d) t tb]; exact h.1.trans qc))
    by_cases sf : s = f (v d p)
    · apply Or.inl
      apply takes (by dsimp [size]; omega)
      exact sf ▸ (ix.pair d p hp) ▸ (ho _).1
    obtain ⟨r,rb,eq⟩ := dest pb ps sf
    refine .inr ⟨r,rb,?_,?_,?_,?_⟩
    · change v d p ∈ vertices K.A K.B (sign d r)
      exact eq ▸ ps
    · change v d q ∉ vertices K.A K.B (sign d r)
      exact eq ▸ absent
    · intro big
      have bound : r+3 < size (!d) := by change r < 2+extras (!d) at rb; dsimp [size]; omega
      apply takes bound
      rw [eq,own d big]
      exact (ho _).1

    · intro one t tb hit
      apply takes tb
      subst r
      exact eq ▸ hit
  · exact fun p hp => sx.broad (ix.inside false p hp)
  · intro p y hp l
    let S := (Finset.range (size false)).erase p
    have sub : S.image (v false) ⊆ near (v true y) := by
      intro x hx
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨qp,qb⟩ := Finset.mem_erase.mp hq
      have b := Finset.mem_range.mp qb
      exact near_mem.mpr (l.2.2 q b qp (sx.broad (ix.inside false q b))).symm
    have inj : Set.InjOn (v false) (↑S : Set Nat) := fun p pp q qq e =>
      ix.inj false p q (Finset.mem_range.mp (Finset.mem_erase.mp pp).2) (Finset.mem_range.mp (Finset.mem_erase.mp qq).2) e
    have le := Finset.card_le_card sub
    rw [Finset.card_image_of_injOn inj,nearFive] at le
    have sz : S.card = 7 := by change ((Finset.range (size false)).erase p).card = 7; rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hp),Finset.card_range]; rfl
    omega

  · exact fun p hp => Finset.disjoint_left.mp sx.missing (ix.inside false p hp)
  · intro p hp
    rw [bc]; exact Split.sevenBackup K ho sx.omissions (ix.inside false p hp) (by change 7 ≤ C.card; omega)
  · intro p q hp hq pq
    rw [bc,bc]
    by_contra! weak
    let T : Finset V := {v false p,v false q}
    have sub : T ⊆ C := by intro x hx; rcases Finset.mem_insert.mp hx with e|r; exact e ▸ ix.inside false p hp; exact Finset.mem_singleton.mp r ▸ ix.inside false q hq
    have lim := Restricted.sparseRowsAtEight K ho pref clean n.ge sub (fun x hx => sx.omissions x (sub hx))
      (fun x hx => by rcases Finset.mem_insert.mp hx with e|r; exact e ▸ (by omega); exact Finset.mem_singleton.mp r ▸ (by omega))
    have card : T.card = 2 := Finset.card_pair (nearEq false p q hp hq pq)
    omega
  · intro p hp
    rw [bc]; exact actualBackupWidth K ho (ix.inside false p hp)
  · intro S y sub hy all
    have incl : S.image (v false) ⊆ near (v true y) ∩ C := by
      intro x hx
      obtain ⟨p,ps,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_inter.mpr ⟨near_mem.mpr ((geom false p y).mp (all p ps)).symm,ix.inside false p (Finset.mem_range.mp (sub ps))⟩
    have bound := (Finset.card_le_card incl).trans (Restricted.corePencilsAtMostFour K ho pref c clean.sub clean.rows clean.tags _)
    rwa [Finset.card_image_of_injOn (fun i hi j hj e => ix.inj false i j (Finset.mem_range.mp (sub hi)) (Finset.mem_range.mp (sub hj)) e)] at bound
  · intro i a b hi ha hb weak ma mb
    have ib : 5+i < size false := by dsimp [size]; omega
    rw [bc] at weak
    have width := Restricted.eightRowThin K (sx.omissions _ (ix.inside false _ ib)) n.ge weak
    have mem' (z) (hz : z < size true) (hit : mem true z (2+i)) : v true z ∈ sector K (!c) (f (v false (5+i))) := by
      change v true z ∈ vertices K.A K.B (sign true (2+i)) at hit
      rw [own true (by omega),show 2+i+3=5+i by omega] at hit
      exact Finset.mem_inter.mpr ⟨hit,mem_sameColor.mpr (col true z hz)⟩
    exact ix.inj true a b ha hb (Finset.card_le_one.mp width _ (mem' a ha ma) _ (mem' b hb mb))

theorem squareProducesModel (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    (c : Bool) (a : (core K.A K.B c).card = 8) (b : (core K.A K.B (!c)).card = 9) :
    ∃ m, Rules m ∧ Ordering m := by
  have sizes (d : Bool) : (core K.A K.B (side c d)).card = size d := by cases d; exact a; exact b
  obtain ⟨sx⟩ := layoutFor K ho pref five c sizes
  obtain ⟨ix⟩ := makeIndex K ho pref five c sizes
  obtain ⟨m,valid⟩ := rulesFromIndex K ho pref five sizes sx ix
  exact sortable m valid

end Cached8101.EN9
#print axioms Cached8101.EN9.rulesFromIndex
