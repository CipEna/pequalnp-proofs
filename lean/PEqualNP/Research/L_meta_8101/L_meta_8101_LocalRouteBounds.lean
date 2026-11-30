import PEqualNP.Research.L_meta_8101.L_meta_8101_TwoPerOwnedRoute
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)

theorem rowOnFreeBlock (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c D} (sub : D ⊆ core K.A K.B c) {p} (pd : p ∈ D)
    (block : ∀ s ∈ freeFor K f c, p ∈ vertices K.A K.B s → D ⊆ vertices K.A K.B s) : Row K f c D p := by
  classical
  let X := backupsOf K f c p
  have hp := sub pd
  have pc := (coreMem.mp hp).1
  refine ⟨X,fun w hw => (Finset.mem_filter.mp hw).1,actualBackupWidth K ho hp,fun w hw => (Finset.mem_filter.mp hw).2,?_⟩
  intro q hq
  obtain ⟨qp,qd⟩ := Finset.mem_erase.mp hq
  have qc := (coreMem.mp (sub qd)).1
  have req : p ∈ nearCover q := mem_nearCover.mpr (.inl ⟨pc.trans qc.symm,qp.symm⟩)
  obtain ⟨s,sp,ok⟩ := mem_realized K.covers (nearCovers _) (nearMinimal _) req
  have ps := mem_positions.mp sp
  have absent : q ∉ vertices K.A K.B s := by intro hit; have b := mem_nearCover.mp (ok hit); simp at b
  have adj {y} (hy : y ∈ vertices K.A K.B s) (yc : color y = !c) : plane.Adj q y :=
    (mem_nearCover.mp (ok hy)).resolve_left (fun a => negFlip c (yc.symm.trans (a.1.trans qc)))
  by_cases eq : s = f p
  · exact .inl (fun _ hy yc => adj (eq ▸ hy) yc)
  rcases Finset.mem_union.mp (backupSignDestination K ho pref pc ps eq) with sf|ex
  · exact (absent (block s sf ps qd)).elim
  · obtain ⟨w,wu,ws⟩ := Finset.mem_image.mp ex
    have wc := (coreMem.mp (Finset.mem_sdiff.mp wu).1).1
    exact .inr ⟨w,Finset.mem_filter.mpr ⟨wu,ws ▸ ps⟩,near_mem.mpr (adj (ws ▸ (ho w).1) wc).symm,ws ▸ absent⟩

theorem eightRowThin (K : Candidate) {f : V → OperandId 20} {c D p} (row : Row K f c D p)
    (eight : 8 ≤ D.card) (one : (backupsOf K f c p).card ≤ 1) : (sector K (!c) (f p)).card ≤ 1 := by
  classical
  obtain ⟨X,hx,_,att,uses⟩ := row
  have sub : X ⊆ backupsOf K f c p := fun w wx => Finset.mem_filter.mpr ⟨hx wx,att w wx⟩
  have xc := (Finset.card_le_card sub).trans one
  let Z := X.biUnion near
  have cap : Z.card ≤ 5 := (Finset.card_biUnion_le_card_mul X near 5 (fun a _ => (nearFive a).le)).trans (by omega)
  have le := Finset.card_le_card_sdiff_add_card (s := D) (t := Z)
  obtain ⟨q,qh,r,rh,qr⟩ := Finset.one_lt_card.mp (show 1 < ((D \ Z).erase p).card by
    rw [Finset.card_erase_eq_ite]; split <;> omega)
  have line (v) (hv : v ∈ (D \ Z).erase p) : sector K (!c) (f p) ⊆ near v := by
    obtain ⟨vp,h⟩ := Finset.mem_erase.mp hv
    obtain ⟨vd,out⟩ := Finset.mem_sdiff.mp h
    have own := (uses v (Finset.mem_erase.mpr ⟨vp,vd⟩)).resolve_right (fun ⟨w,wx,vw,_⟩ => out (Finset.mem_biUnion.mpr ⟨w,wx,vw⟩))
    exact fun y hy => near_mem.mpr (own y (Finset.mem_inter.mp hy).1 (mem_sameColor.mp (Finset.mem_inter.mp hy).2))
  have incl : sector K (!c) (f p) ⊆ near q ∩ near r := fun y hy => Finset.mem_inter.mpr ⟨line q qh hy,line r rh hy⟩
  exact (Finset.card_le_card incl).trans (commonSmall q r qr)

theorem taggedClientLocalization (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) {c s p} (pt : p ∈ tagged f c) (cl : p ∈ Split.clients K f c s) :
    p ∈ localizedTags K f c s := by
  classical
  obtain ⟨m,mc,mp,shape⟩ := tagPartner ho pt
  obtain ⟨ps,y,yc,hit,loc⟩ := (show Split.routes K f c s p from (Finset.mem_filter.mp cl).2)
  rw [shape,Finset.mem_insert,Finset.mem_singleton] at hit
  have pc := mem_sameColor.mp (Finset.mem_filter.mp pt).1
  have ym := hit.resolve_left (fun e => negFlip c (yc.symm.trans ((congrArg color e).trans pc)))
  exact localizedMem.mpr ⟨pt,ps,m,mp,fun q hq => ym ▸ loc hq⟩

theorem unpairedOverlap (K : Candidate) (f : V → OperandId 20) (c : Bool) (W : Finset V) :
    (∑ p ∈ W, (backupsOf K f c p).card) = ∑ w ∈ extraOwners K f (!c),
      (W.filter fun p => p ∈ vertices K.A K.B (f w)).card := by
  classical
  simp only [backupsOf,Finset.card_eq_sum_ones,Finset.sum_filter]
  exact Finset.sum_comm

end Cached8101.Restricted
#print axioms Cached8101.Restricted.eightRowThin
