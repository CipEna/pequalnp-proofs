import PEqualNP.Research.L_meta_8101.L_meta_8101_OfflineCheckpoint
namespace Cached8101
open SixCore (core coreMem taggedInCore)

/-- With 42 preferred owners and 40 signs, k shared signs leave k-2 unowned. -/
theorem sharedUnusedCount {A B : Fin 20 → Finset V} {f : V → OperandId 20}
    (ho : ∀ v, Owns A B v (f v)) :
    ((Finset.univ : Finset (OperandId 20)) \ (ownerSides f true ∪ ownerSides f false)).card + 2 =
      (paired f).card := by
  let U := ownerSides f true ∪ ownerSides f false
  have positions : U.card + (paired f).card = 42 := by
    simpa [U,paired,ownerCount ho] using Finset.card_union_add_card_inter (ownerSides f true) (ownerSides f false)
  have holes := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
  have total : (Finset.univ : Finset (OperandId 20)).card = 40 := by decide
  change (Finset.univ \ U).card + 2 = (paired f).card
  omega

def unusedSigns (f : V → OperandId 20) :=
  (Finset.univ : Finset (OperandId 20)) \ (ownerSides f true ∪ ownerSides f false)

theorem memUnused {f : V → OperandId 20} {i} : i ∈ unusedSigns f ↔ ∀ v, f v ≠ i := by
  classical
  constructor
  · intro hi v eq
    have mem : i ∈ ownerSides f (color v) := Finset.mem_image.mpr ⟨v,mem_sameColor.mpr rfl,eq⟩
    apply (Finset.mem_sdiff.mp hi).2
    cases h : color v
    · exact Finset.mem_union_right _ (h ▸ mem)
    · exact Finset.mem_union_left _ (h ▸ mem)
  · intro none
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro h
    rcases Finset.mem_union.mp h with l|r <;> obtain ⟨v,_,e⟩ := Finset.mem_image.mp ‹_› <;> exact none v e

def sector (K : Candidate) (c : Bool) (i : OperandId 20) :=
  vertices K.A K.B i ∩ sameColor c

def pureSigns (K : Candidate) (f : V → OperandId 20) (c : Bool) :=
  (unusedSigns f).filter fun i => (vertices K.A K.B i).Nonempty ∧ vertices K.A K.B i ⊆ sameColor c

def freeFor (K : Candidate) (f : V → OperandId 20) (c : Bool) :=
  unusedSigns f \ pureSigns K f (!c)

theorem freeOfHit {K : Candidate} {f : V → OperandId 20} {c i p}
    (unused : i ∈ unusedSigns f) (pc : color p = c) (hit : p ∈ vertices K.A K.B i) :
    i ∈ freeFor K f c := by
  apply Finset.mem_sdiff.mpr
  refine ⟨unused,fun hp => ?_⟩
  have opp := mem_sameColor.mp ((Finset.mem_filter.mp hp).2.2 hit)
  exact negFlip c (opp.symm.trans pc)

theorem corePureSign (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) {c p} (pd : p ∈ core K.A K.B c) :
    ∃ i ∈ pureSigns K f c, i ∈ freeFor K f c ∧ p ∈ sector K c i := by
  obtain ⟨pc,none⟩ := coreMem.mp pd
  obtain ⟨i,pi,one,unused⟩ := unusedPure K.covers ho none
  have ui := memUnused.mpr unused
  exact ⟨i,Finset.mem_filter.mpr ⟨ui,⟨p,pi⟩,pc ▸ one⟩,freeOfHit ui pc pi,
    Finset.mem_inter.mpr ⟨pi,mem_sameColor.mpr pc⟩⟩

theorem pureSubsetFree {K : Candidate} {f : V → OperandId 20} {c} :
    pureSigns K f c ⊆ freeFor K f c := by
  intro i hi
  obtain ⟨ui,⟨p,hit⟩,pure⟩ := Finset.mem_filter.mp hi
  exact freeOfHit ui (mem_sameColor.mp (pure hit)) hit

noncomputable def unpairedCoreSigns (K : Candidate) (f : V → OperandId 20) (c : Bool) :=
  (SixCore.core K.A K.B (!c) \ tagged f (!c)).image f

def localizes (K : Candidate) (f : V → OperandId 20) (c : Bool) (i : OperandId 20) (p : V) : Prop :=
  p ∈ sector K c i ∧ ∃ y, f y = f p ∧ ∀ q ∈ (sector K c i).erase p, q ∈ near y

noncomputable def localizedTags (K : Candidate) (f : V → OperandId 20) (c : Bool) (i : OperandId 20) :
    Finset V :=
  @Finset.filter V (localizes K f c i) (Classical.decPred _) (tagged f c)

theorem localizedMem {K : Candidate} {f : V → OperandId 20} {c i p} :
    p ∈ localizedTags K f c i ↔ p ∈ tagged f c ∧ localizes K f c i p := by
  classical
  exact Finset.mem_filter

theorem boolOpposite {c d : Bool} (h : c ≠ d) : d = !c := by
  cases c <;> cases d <;> trivial

theorem backupSignDestination (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c p s}
    (pc : color p = c) (ps : p ∈ vertices K.A K.B s) (nf : s ≠ f p) :
    s ∈ freeFor K f c ∪ unpairedCoreSigns K f c := by
  classical
  by_cases hu : s ∈ unusedSigns f
  · exact Finset.mem_union_left _ (freeOfHit hu pc ps)
  · have someOwner : ∃ w, f w = s := by
      by_contra! none
      exact hu (memUnused.mpr none)
    obtain ⟨w,ws⟩ := someOwner
    have pw : p ≠ w := fun e => nf (ws.symm.trans (congrArg f e.symm))
    have wc : color w = !c := by
      have ne : c ≠ color w := fun e => pw ((ho w).2 p (ws ▸ ps) (pc.trans e))
      exact boolOpposite ne
    have hn : SixCore.NoSingle K.A K.B w := fun h => pw (Finset.mem_singleton.mp ((pref w h) ▸ (ws ▸ ps)))
    have nt : w ∉ tagged f (!c) := by
      intro hw
      obtain ⟨q,hq,eq⟩ := tagPerColor (Finset.mem_filter.mp hw).2 c
      have pq := (ho q).2 p ((eq.trans ws) ▸ ps) (pc.trans (mem_sameColor.mp hq).symm)
      exact nf ((eq.trans ws).symm.trans (congrArg f pq.symm))
    apply Finset.mem_union_right
    unfold unpairedCoreSigns
    exact Finset.mem_image.mpr
      ⟨w,Finset.mem_sdiff.mpr ⟨coreMem.mpr ⟨wc,hn⟩,nt⟩,ws⟩

theorem tagBackupWitness (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c p}
    (pt : p ∈ tagged f c) :
    ∃ s ∈ freeFor K f c ∪ unpairedCoreSigns K f c, p ∈ sector K c s ∧
      ∃ y, f y = f p ∧ ∀ q ∈ (sector K c s).erase p, q ∈ near y := by
  classical
  have pc : color p = c := mem_sameColor.mp (Finset.mem_filter.mp pt).1
  obtain ⟨y,yc,yp,shape⟩ := tagPartner ho pt
  have ypMem : y ∈ vertices K.A K.B (f p) := yp ▸ (ho y).1
  have cy : color y ≠ color p := fun e => negFlip c (yc.symm.trans (e.trans pc))
  have forbidden : ∀ w ∈ ({y} : Finset V), color w ≠ color p := by simpa using cy
  obtain ⟨s,sp,dis,loc⟩ := backup K.disjoint K.width K.covers p {y} forbidden
  have ps : p ∈ vertices K.A K.B s := mem_positions.mp sp
  have nf : s ≠ f p := fun eq => Finset.disjoint_left.mp dis (eq ▸ ypMem) (Finset.mem_singleton_self _)
  have dest := backupSignDestination K ho pref pc ps nf
  refine ⟨s,dest,Finset.mem_inter.mpr ⟨ps,mem_sameColor.mpr pc⟩,y,yp,?_⟩
  intro q hq
  obtain ⟨qp,qs⟩ := Finset.mem_erase.mp hq
  obtain ⟨hit,qc⟩ := Finset.mem_inter.mp qs
  obtain ⟨v,hv,adj⟩ := loc q hit ((mem_sameColor.mp qc).trans pc.symm) qp
  have eq : v = y := Finset.mem_singleton.mp hv
  exact near_mem.mpr (eq ▸ adj.symm)

theorem coverByMembership {T : Finset V} {U : Finset (OperandId 20)} {L : OperandId 20 → Finset V}
    (h : ∀ p ∈ T, ∃ s ∈ U, p ∈ L s) : T ⊆ U.biUnion L :=
  fun p hp => Finset.mem_biUnion.mpr (h p hp)

theorem tagBackupMem (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c p} (pt : p ∈ tagged f c) :
    ∃ s ∈ freeFor K f c ∪ unpairedCoreSigns K f c, p ∈ localizedTags K f c s := by
  obtain ⟨s,hs,ps,l,lp,all⟩ := tagBackupWitness K ho pref (c := c) (p := p) pt
  exact ⟨s,hs,(localizedMem (K := K) (f := f) (c := c) (i := s) (p := p)).mpr ⟨pt,ps,l,lp,all⟩⟩

theorem allTagBackups (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c : Bool) :
    tagged f c ⊆ (freeFor K f c ∪ unpairedCoreSigns K f c).biUnion (localizedTags K f c) :=
  coverByMembership (T := tagged f c) (U := freeFor K f c ∪ unpairedCoreSigns K f c) (L := localizedTags K f c)
    (fun p hp => tagBackupMem K ho pref (c := c) (p := p) hp)

theorem localizedSubsetSector (K : Candidate) (f : V → OperandId 20) (c : Bool) (i) :
    localizedTags K f c i ⊆ sector K c i := fun _ hp => (localizedMem.mp hp).2.1

theorem twoTagsBoundSector (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) {c i}
    (two : 2 ≤ (localizedTags K f c i).card) : (sector K c i).card ≤ 3 := by
  obtain ⟨p,hp,r,hr,pr⟩ := Finset.one_lt_card.mp two
  obtain ⟨pt,ps,y,yp,first⟩ := localizedMem.mp hp
  obtain ⟨rt,rs,z,zr,second⟩ := localizedMem.mp hr
  have pc := mem_sameColor.mp (Finset.mem_filter.mp pt).1
  have rc := mem_sameColor.mp (Finset.mem_filter.mp rt).1
  have yz : y ≠ z := fun eq => pr (sameOwnerInjective ho (pc.trans rc.symm)
    (yp.symm.trans ((congrArg f eq).trans zr)))
  let S := sector K c i
  have sub : (S.erase p).erase r ⊆ near y ∩ near z := by
    intro q hq
    obtain ⟨qr,qp⟩ := Finset.mem_erase.mp hq
    exact Finset.mem_inter.mpr ⟨first q qp,second q (Finset.mem_erase.mpr ⟨qr,(Finset.mem_erase.mp qp).2⟩)⟩
  have b := (Finset.card_le_card sub).trans (commonSmall y z yz)
  have e1 := Finset.card_erase_add_one (show p ∈ S from ps)
  have e2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨pr.symm,rs⟩ : r ∈ S.erase p)
  change S.card ≤ 3
  omega

theorem threeTagCapacity (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (c : Bool) (i) : (localizedTags K f c i).card ≤ 3 := by
  by_cases two : 2 ≤ (localizedTags K f c i).card
  · exact (Finset.card_le_card (localizedSubsetSector K f c i)).trans (twoTagsBoundSector K ho two)
  · omega

end Cached8101
#print axioms Cached8101.allTagBackups
#print axioms Cached8101.threeTagCapacity
