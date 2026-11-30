import PEqualNP.Research.L_meta_8101.L_meta_8101_SingletonBackupCounts
namespace Cached8101.Split
open SixCore (core coreMem taggedInCore)

/-- When four clients of p lie on q's pencil, at least two must also lie in
q's operand. For each outside client the three other points cannot use p
after a single omission, leaving only two pencils unless q occurs. -/
theorem fourCrowdsPartner (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c p q} (om : Omissions K f c) (qp : q ≠ p)
    (pu : p ∈ extraOwners K f (!c)) (qd : q ∈ core K.A K.B (!c))
    {R : Finset V} (four : 4 ≤ R.card) (all : R ⊆ coreClients K f c p) (line : R ⊆ near q) :
    2 ≤ (R ∩ vertices K.A K.B (f q)).card := by
  classical
  let Q := vertices K.A K.B (f q)
  have col (r) (hr : r ∈ R) : r ∈ core K.A K.B c := (Finset.mem_filter.mp (all hr)).1
  have att (r) (hr : r ∈ R) : r ∈ vertices K.A K.B (f p) := (Finset.mem_filter.mp (all hr)).2
  have rev (r) (hr : r ∈ R \ Q) : q ∈ vertices K.A K.B (f r) := by
    obtain ⟨rr,out⟩ := Finset.mem_sdiff.mp hr
    by_contra miss
    obtain ⟨y,yr,opp⟩ := otherOnOwned ho (col r rr)
    have yc : color y = !c := by revert opp; cases c <;> cases color y <;> decide
    obtain ⟨X,hx,_,meets,omits⟩ := om r (col r rr)
    let F := backupsOf K f c r
    have xb : X ⊆ F := fun w hw => Finset.mem_filter.mpr ⟨hx hw,meets w hw⟩
    have pp : p ∈ F := Finset.mem_filter.mpr ⟨pu,att r rr⟩
    let Z := insert y (F.erase p)
    have nq : q ∉ Z := by
      intro h
      rcases Finset.mem_insert.mp h with eq|rest
      · exact miss (eq ▸ yr)
      · exact out (Finset.mem_filter.mp (Finset.mem_erase.mp rest).2).2
    have zsize : Z.card ≤ 2 := by
      have cap : F.card ≤ 2 := actualBackupWidth K ho (col r rr)
      have er := Finset.card_erase_add_one pp
      have le := Finset.card_insert_le y (F.erase p)
      change (insert y (F.erase p)).card ≤ 2
      omega
    have sub : R.erase r ⊆ near q ∩ Z.biUnion near := by
      intro t ht
      obtain ⟨tr,rt⟩ := Finset.mem_erase.mp ht
      refine Finset.mem_inter.mpr ⟨line rt,?_⟩
      rcases omits t (Finset.mem_erase.mpr ⟨tr,col t rt⟩) with own|⟨w,wx,tw,avoid⟩
      · exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_insert_self _ _,near_mem.mpr (own y yr yc).symm⟩
      · exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨fun e => avoid (e ▸ att t rt),xb wx⟩),tw⟩
    have size := (Finset.card_le_card sub).trans ((pencilMeets nq).trans zsize)
    have er := Finset.card_erase_add_one rr
    omega
  have le := twoReverseClients K ho qd (F := R \ Q) (c := c)
    (fun r hr => mem_sameColor.mpr (coreMem.mp (col r (Finset.mem_sdiff.mp hr).1)).1)
    (fun r hr => ⟨(Finset.mem_sdiff.mp hr).2,rev r hr⟩)
  have total := Finset.card_sdiff_add_card_inter R Q
  change 2 ≤ (R ∩ Q).card
  omega

theorem mutuallyPencilled (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c p q} (om : Omissions K f c) (pq : p ≠ q)
    (pd : p ∈ core K.A K.B (!c)) (qd : q ∈ core K.A K.B (!c))
    (opposite : coreClients K f c q ⊆ near p)
    {R : Finset V} (all : R ⊆ coreClients K f c p) (line : R ⊆ near q) : R.card ≤ 3 := by
  classical
  by_contra! four
  by_cases tag : p ∈ tagged f (!c)
  · obtain ⟨l,_,_,shape⟩ := tagPartner ho tag
    have sub : R ⊆ {l} := by
      intro t ht
      obtain ⟨td,hit⟩ := Finset.mem_filter.mp (all ht)
      rw [shape,Finset.mem_insert,Finset.mem_singleton] at hit
      exact Finset.mem_singleton.mpr (hit.resolve_left (fun eq => negFlip c
        ((coreMem.mp pd).1.symm.trans ((congrArg color eq.symm).trans (coreMem.mp td).1))))
    have le := Finset.card_le_card sub
    simp at le
    omega
  · have many := fourCrowdsPartner K ho pref om pq.symm (Finset.mem_sdiff.mpr ⟨pd,tag⟩) qd four all line
    have sub : R ∩ vertices K.A K.B (f q) ⊆ near q ∩ near p := by
      intro t ht
      obtain ⟨tr,tq⟩ := Finset.mem_inter.mp ht
      exact Finset.mem_inter.mpr ⟨line tr,opposite (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (all tr)).1,tq⟩)⟩
    have b := (Finset.card_le_card sub).trans (commonSmall q p pq.symm)
    omega
end Cached8101.Split
#print axioms Cached8101.Split.mutuallyPencilled
