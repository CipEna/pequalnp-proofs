import PEqualNP.Research.L_meta_8101.L_meta_8101_UniqueRoutes
namespace Cached8101.Split
open SixCore (core coreMem taggedInCore)

theorem sevenClientCap (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c w} (om : Omissions K f c) (tags : 4 ≤ (tagged f c).card) (wu : w ∈ extraOwners K f (!c))
    (large : 9 ≤ (core K.A K.B c).card) : (coreClients K f c w).card ≤ 7 := by
  classical
  let T := coreClients K f c w
  have tc : T ⊆ core K.A K.B c := Finset.filter_subset _ _
  by_contra! big
  have largeT : 8 ≤ T.card := by change 7 < T.card at big; omega
  have cut (p : V) (pt : p ∈ T) : ∃ Y : Finset V, Y.card ≤ 2 ∧ T.erase p ⊆ Y.biUnion near := by
    have pd := tc pt
    have wp : w ∈ backupsOf K f c p := Finset.mem_filter.mpr ⟨wu,(Finset.mem_filter.mp pt).2⟩
    have e := Finset.card_erase_add_one wp
    have width := actualBackupWidth K ho pd
    obtain ⟨y,hy,opp⟩ := otherOnOwned ho pd
    have yc : color y = !c := by revert opp; cases c <;> cases color y <;> decide
    obtain ⟨X,hx,_,attends,omits⟩ := om p pd
    let Y := insert y ((backupsOf K f c p).erase w)
    have cap := Finset.card_insert_le y ((backupsOf K f c p).erase w)
    refine ⟨Y,by dsimp only [Y]; omega,?_⟩
    intro q hq
    obtain ⟨qp,qt⟩ := Finset.mem_erase.mp hq
    rcases omits q (Finset.mem_erase.mpr ⟨qp,tc qt⟩) with all | ⟨z,zx,qz,avoid⟩
    · exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_insert_self _ _,near_mem.mpr (all y hy yc).symm⟩
    · have zw : z ≠ w := fun eq => avoid (eq ▸ (Finset.mem_filter.mp qt).2)
      have zp : z ∈ backupsOf K f c p := Finset.mem_filter.mpr ⟨hx zx,attends z zx⟩
      exact Finset.mem_biUnion.mpr ⟨z,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨zw,zp⟩),qz⟩
  obtain ⟨Y,width,sub⟩ := twoLinesAfterDeletion largeT (fun a =>
    (Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl tc)).trans
      (corePencilsAtMostFour K ho pref c om tags a)) cut
  have small := nineArbitraryPair K ho pref om tags large width
  have inc : T ⊆ core K.A K.B c ∩ Y.biUnion near := fun q hq => Finset.mem_inter.mpr ⟨tc hq,sub hq⟩
  have := (Finset.card_le_card inc).trans small
  omega

theorem nineOwnedPencil (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c p} (om : Omissions K f c) (tags : 4 ≤ (tagged f c).card) (pd : p ∈ core K.A K.B c)
    (large : 9 ≤ (core K.A K.B c).card) :
    ∃ q ∈ (core K.A K.B c).erase p, ∀ y ∈ vertices K.A K.B (f p),
      color y = !c → plane.Adj q y := by
  classical
  let D := core K.A K.B c
  obtain ⟨X,hx,width,_,uses⟩ := om p pd
  let S := X.biUnion near
  have cap := sevenFromBackups K ho pref c om tags hx width
  change (D ∩ S).card ≤ 7 at cap
  have sum := Finset.card_sdiff_add_card_inter D S
  change 9 ≤ D.card at large
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < ((D \ S).erase p).card by
    rw [Finset.card_erase_eq_ite]; split <;> omega)
  obtain ⟨qp,h⟩ := Finset.mem_erase.mp hq
  obtain ⟨qd,out⟩ := Finset.mem_sdiff.mp h
  have erased := Finset.mem_erase.mpr ⟨qp,qd⟩
  exact ⟨q,erased,(uses q erased).resolve_right
    (fun ⟨w,wx,qw,_⟩ => out (Finset.mem_biUnion.mpr ⟨w,wx,qw⟩))⟩

theorem tagTargetCap (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) {c p} (pt : p ∈ tagged f c) :
    (coreClients K f (!c) p).card ≤ 1 := by
  obtain ⟨l,_,_,shape⟩ := tagPartner ho pt
  have pc := mem_sameColor.mp (Finset.mem_filter.mp pt).1
  have sub : coreClients K f (!c) p ⊆ {l} := by
    intro r hr
    obtain ⟨rd,hit⟩ := Finset.mem_filter.mp hr
    rw [shape,Finset.mem_insert,Finset.mem_singleton] at hit
    exact Finset.mem_singleton.mpr (hit.resolve_left (fun eq => negFlip c
      ((coreMem.mp rd).1.symm.trans ((congrArg color eq).trans pc))))
  simpa using Finset.card_le_card sub

theorem commonFourImpossible (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) {c} (om : Omissions K f c) {p z q}
    (pu : p ∈ extraOwners K f (!c)) (zu : z ∈ extraOwners K f (!c)) (pz : p ≠ z) (qc : color q = !c)
    {R : Finset V} (four : 4 ≤ R.card) (line : R ⊆ near q)
    (atP : R ⊆ coreClients K f c p) (atZ : R ⊆ coreClients K f c z) : False := by
  classical
  have own (r) (hr : r ∈ R) : q ∈ vertices K.A K.B (f r) := by
    obtain ⟨rd,rp⟩ := Finset.mem_filter.mp (atP hr)
    obtain ⟨y,hit,dif⟩ := otherOnOwned ho rd
    have yc := boolOpposite (Ne.symm dif)
    let F := backupsOf K f c r
    have pp : p ∈ F := Finset.mem_filter.mpr ⟨pu,rp⟩
    have zz : z ∈ F := Finset.mem_filter.mpr ⟨zu,(Finset.mem_filter.mp (atZ hr)).2⟩
    have eq : ({p,z} : Finset V) = F := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset pp (Finset.singleton_subset_iff.mpr zz)) (by
        have cap : F.card ≤ 2 := actualBackupWidth K ho rd; simpa [pz] using cap)
    obtain ⟨X,hx,_,att,uses⟩ := om r rd
    have sub : R.erase r ⊆ near y ∩ near q := by
      intro t ht
      obtain ⟨tr,rt⟩ := Finset.mem_erase.mp ht
      have h := uses t (Finset.mem_erase.mpr ⟨tr,(Finset.mem_filter.mp (atP rt)).1⟩)
      have done := h.resolve_right (fun ⟨w,wx,_,out⟩ => by
        have mem : w ∈ F := Finset.mem_filter.mpr ⟨hx wx,att w wx⟩
        rw [← eq,Finset.mem_insert,Finset.mem_singleton] at mem
        exact mem.elim (fun e => out (e ▸ (Finset.mem_filter.mp (atP rt)).2))
          (fun e => out (e ▸ (Finset.mem_filter.mp (atZ rt)).2)))
      exact Finset.mem_inter.mpr ⟨near_mem.mpr (done y hit yc).symm,line rt⟩
    have same : y = q := by
      by_contra neq
      have le := (Finset.card_le_card sub).trans (commonSmall y q neq)
      have er := Finset.card_erase_add_one hr
      omega
    exact same ▸ hit
  have cap := oppositeClientWidth K ho (a := q) (c := c) (F := R)
    (fun r hr => mem_sameColor.mpr (coreMem.mp (Finset.mem_filter.mp (atP hr)).1).1) qc own
  omega
end Cached8101.Split
#print axioms Cached8101.Split.commonFourImpossible
