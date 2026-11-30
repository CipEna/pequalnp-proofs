import PEqualNP.Research.L_meta_8101.L_meta_8101_RestrictedSecants
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)

structure Broad (K : Candidate) (f : V → OperandId 20) (c : Bool) (j h : OperandId 20) : Prop where
  broad : core K.A K.B c ⊆ vertices K.A K.B j
  ju : j ∈ unusedSigns f
  hu : h ∈ unusedSigns f
  diff : j ≠ h
  free : ∀ s ∈ freeFor K f c, s = j ∨ s = h

theorem rowOfBroad (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c j h} (layout : Broad K f c j h) {D : Finset V} (sub : D ⊆ core K.A K.B c)
    {p} (pd : p ∈ core K.A K.B c)
    (block : ∀ q ∈ D.erase p, p ∈ vertices K.A K.B h →
      (∀ y ∈ sector K (!c) h, plane.Adj q y) → False) : Row K f c D p := by
  classical
  let X := backupsOf K f c p
  have pc := (coreMem.mp pd).1
  refine ⟨X,fun w hw => (Finset.mem_filter.mp hw).1,actualBackupWidth K ho pd,fun w hw => (Finset.mem_filter.mp hw).2,?_⟩
  intro q dq
  obtain ⟨qp,qd⟩ := Finset.mem_erase.mp dq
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
  · rcases layout.free s sf with sj|sh
    · exact (absent (sj ▸ layout.broad (sub qd))).elim
    · subst s
      exact (block q dq ps (fun y hy => adj (Finset.mem_inter.mp hy).1
        (mem_sameColor.mp (Finset.mem_inter.mp hy).2))).elim
  · obtain ⟨w,wu,ws⟩ := Finset.mem_image.mp ex
    have wc := (coreMem.mp (Finset.mem_sdiff.mp wu).1).1
    exact .inr ⟨w,Finset.mem_filter.mpr ⟨wu,ws ▸ ps⟩,near_mem.mpr (adj (ws ▸ (ho w).1) wc).symm,ws ▸ absent⟩

theorem outsideRows (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c j h} (layout : Broad K f c j h) {D : Finset V} (sub : D ⊆ core K.A K.B c)
    {p} (pd : p ∈ core K.A K.B c) (missing : p ∉ vertices K.A K.B h) :
    Row K f c D p := rowOfBroad K ho pref layout sub pd (fun _ _ hit _ => missing hit)

theorem rowNeedsTwo (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c D} (sub : D ⊆ core K.A K.B c) (om : ∀ p ∈ D, Row K f c D p)
    (tags : 4 ≤ (D ∩ tagged f c).card) (nine : 9 ≤ D.card)
    {p} (pd : p ∈ core K.A K.B c) (row : Row K f c D p) : (backupsOf K f c p).card = 2 := by
  classical
  obtain ⟨y,hy,diff⟩ := otherOnOwned ho pd
  have yc := boolOpposite (Ne.symm diff)
  obtain ⟨X,hx,_,attends,uses⟩ := row
  have incl : X ⊆ backupsOf K f c p := fun w hw => Finset.mem_filter.mpr ⟨hx hw,attends w hw⟩
  have le := Finset.card_le_card incl
  have lim := actualBackupWidth K ho pd
  by_contra ne
  have ins := Finset.card_insert_le y X
  have bound := nineArbitraryPair K ho pref sub om tags nine (X := insert y X) (by omega)
  have cov : D.erase p ⊆ D ∩ (insert y X).biUnion near := by
    intro q hq
    refine Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hq).2,?_⟩
    rcases uses q hq with all | ⟨w,wx,qw,_⟩
    · exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_insert_self _ _,near_mem.mpr (all y hy yc).symm⟩
    · exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_insert_of_mem wx,qw⟩
  have b := (Finset.card_le_card cov).trans bound
  rw [Finset.card_erase_eq_ite] at b
  split at b <;> omega

theorem onlyOneBackup (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) {c j h} (layout : Broad K f c j h)
    {p} (pd : p ∈ core K.A K.B c) (hit : p ∈ vertices K.A K.B h) :
    (backupsOf K f c p).card ≤ 1 := by
  classical
  let F := backupsOf K f c p
  let P := positions K.A K.B p
  have jp : j ∈ P := mem_positions.mpr (layout.broad pd)
  have hp : h ∈ P.erase j := Finset.mem_erase.mpr ⟨layout.diff.symm,mem_positions.mpr hit⟩
  have own : f p ∈ (P.erase j).erase h := Finset.mem_erase.mpr ⟨memUnused.mp layout.hu p,
    Finset.mem_erase.mpr ⟨memUnused.mp layout.ju p,mem_positions.mpr (ho p).1⟩⟩
  have wc {w} (hw : w ∈ F) : color w = !c := (coreMem.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).1).1
  have sub : F.image f ⊆ ((P.erase j).erase h).erase (f p) := by
    rintro i hi
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨wu,att⟩ := Finset.mem_filter.mp hw
    have ne : f w ≠ f p := by
      intro e
      have a : f w ∈ ownerSides f c := Finset.mem_image.mpr ⟨p,mem_sameColor.mpr (coreMem.mp pd).1,e.symm⟩
      have b : f w ∈ ownerSides f (!c) := Finset.mem_image.mpr ⟨w,mem_sameColor.mpr (wc hw),rfl⟩
      exact (Finset.mem_sdiff.mp wu).2 (Finset.mem_filter.mpr ⟨mem_sameColor.mpr (wc hw),sharedFromBoth a b⟩)
    exact Finset.mem_erase.mpr ⟨ne,Finset.mem_erase.mpr ⟨memUnused.mp layout.hu w,
      Finset.mem_erase.mpr ⟨memUnused.mp layout.ju w,mem_positions.mpr att⟩⟩⟩
  have eq := Finset.card_image_of_injOn (f := f) (s := F)
    (fun w hw z hz e => sameOwnerInjective ho ((wc hw).trans (wc hz).symm) e)
  have le := Finset.card_le_card sub
  have er1 := Finset.card_erase_add_one jp
  have er2 := Finset.card_erase_add_one hp
  have er3 := Finset.card_erase_add_one own
  have cap : P.card ≤ 4 := positions_card K.disjoint K.width p
  change F.card ≤ 1
  omega

/-- If two opposite vertices could supply the third unowned sign, a core
vertex using that sign would have too few remaining owner backups. -/
theorem largeAvoidsMixed (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c j h} (layout : Broad K f c j h) (five : (paired f).card = 5)
    (large : 10 ≤ (core K.A K.B c).card) (two : 2 ≤ (sector K (!c) h).card) :
    Disjoint (core K.A K.B c) (vertices K.A K.B h) := by
  classical
  obtain ⟨y,hy,z,hz,yz⟩ := Finset.one_lt_card.mp two
  let E := near y ∩ near z
  let D := core K.A K.B c \ E
  have e : E.card ≤ 1 := commonSmall y z yz
  have sub : D ⊆ core K.A K.B c := Finset.sdiff_subset
  have ix := Finset.card_sdiff_add_card_inter (core K.A K.B c) E
  have le : (core K.A K.B c ∩ E).card ≤ E.card := Finset.card_le_card Finset.inter_subset_right
  have nine : 9 ≤ D.card := by change 9 ≤ (core K.A K.B c \ E).card; omega
  have tags : 4 ≤ (D ∩ tagged f c).card := by
    have inc : tagged f c \ E ⊆ D ∩ tagged f c := by
      intro p hp
      obtain ⟨pt,out⟩ := Finset.mem_sdiff.mp hp
      exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨taggedInCore ho pref c pt,out⟩,pt⟩
    have count := (taggedCount ho c).trans five
    have sum := Finset.card_sdiff_add_card_inter (tagged f c) E
    have ix : (tagged f c ∩ E).card ≤ E.card := Finset.card_le_card Finset.inter_subset_right
    have b := Finset.card_le_card inc
    omega
  have rows (p) (pd : p ∈ core K.A K.B c) : Row K f c D p := by
    apply rowOfBroad K ho pref layout sub pd
    intro q hq _ all
    exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hq).2).2 (Finset.mem_inter.mpr
      ⟨near_mem.mpr (all y hy).symm,near_mem.mpr (all z hz).symm⟩)
  apply Finset.disjoint_left.mpr
  intro p pd hp
  have b := rowNeedsTwo K ho pref sub (fun p ph => rows p (sub ph)) tags nine pd (rows p pd)
  have only := onlyOneBackup K ho layout pd hp
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.largeAvoidsMixed
