import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveSharedElevenCeiling
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)

def Row (K : Candidate) (f : V → OperandId 20) (c : Bool) (D : Finset V) (p : V) : Prop :=
  ∃ X ⊆ core K.A K.B (!c) \ tagged f (!c), X.card ≤ 2 ∧
    (∀ w ∈ X, p ∈ vertices K.A K.B (f w)) ∧
    ∀ q ∈ D.erase p,
      (∀ y ∈ vertices K.A K.B (f p), color y = !c → plane.Adj q y) ∨
      ∃ w ∈ X, q ∈ near w ∧ q ∉ vertices K.A K.B (f w)

theorem taggedUsable (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c p} {D : Finset V} (hD : D ⊆ core K.A K.B c) (om : ∀ p ∈ D, Row K f c D p) (tags : 4 ≤ (D ∩ tagged f c).card) (hp : p ∈ D ∩ tagged f c) :
    ∃ m ∈ tagged f (!c), f m = f p ∧
      ∃ X ⊆ core K.A K.B (!c) \ tagged f (!c), X.card ≤ 2 ∧
        (∀ w ∈ X, p ∈ vertices K.A K.B (f w)) ∧
        ∀ q ∈ D.erase p, q ∈ near m ∨
          ∃ w ∈ X, q ∈ near w ∧ q ∉ vertices K.A K.B (f w) := by
  obtain ⟨m,mc,mp,_⟩ := tagPartner ho (Finset.mem_inter.mp hp).2
  have mt : m ∈ tagged f (!c) := Finset.mem_filter.mpr
    ⟨mem_sameColor.mpr mc,mp ▸ (Finset.mem_filter.mp (Finset.mem_inter.mp hp).2).2⟩
  obtain ⟨X,hx,cap,attends,omits⟩ := om _ (Finset.mem_inter.mp hp).1
  refine ⟨m,mt,mp,X,hx,cap,attends,?_⟩
  intro q hq
  exact (omits q hq).imp_left fun h => near_mem.mpr (h m (mp ▸ (ho m).1) mc).symm

theorem forcedClientOrOwner (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c a p} {D : Finset V} (hD : D ⊆ core K.A K.B c) (om : ∀ p ∈ D, Row K f c D p) (tags : 4 ≤ (D ∩ tagged f c).card) (hp : p ∈ D)
    (need : 4 ≤ (near a ∩ D.erase p).card) :
    p ∈ vertices K.A K.B (f a) ∨ a ∈ vertices K.A K.B (f p) := by
  classical
  by_contra! neither
  obtain ⟨y,hy,opp⟩ := otherOnOwned ho (hD hp)
  have yc : color y = !c := by revert opp; cases c <;> cases color y <;> decide
  obtain ⟨X,_,width,attends,omits⟩ := om _ hp
  have covers : ∀ q ∈ D.erase p, q ∈ near y ∨ ∃ w ∈ X, q ∈ near w := by
    intro q hq
    rcases omits q hq with all | ⟨w,wx,qw,_⟩
    · exact .inl (near_mem.mpr (all y hy yc).symm)
    · exact .inr ⟨w,wx,qw⟩
  have ax := forcePencil (a := a) (m := y) width (fun e => neither.2 (e ▸ hy)) covers need
  exact neither.1 (attends a ax)

theorem noFullCorePencil (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c a} {D : Finset V} (hD : D ⊆ core K.A K.B c) (om : ∀ p ∈ D, Row K f c D p) (tags : 4 ≤ (D ∩ tagged f c).card)
    (ha : a ∈ core K.A K.B (!c) \ tagged f (!c)) (full : near a ⊆ D) : False := by
  classical
  let A := vertices K.A K.B (f a)
  let R := near a ∩ A
  have exceptions : (near a \ A).card ≤ 2 := by
    apply twoReverseClients K ho (Finset.mem_sdiff.mp ha).1 (c := c)
    · intro q hq
      exact mem_sameColor.mpr (coreMem.mp (hD (full (Finset.mem_sdiff.mp hq).1))).1
    · intro q hq
      obtain ⟨qa,out⟩ := Finset.mem_sdiff.mp hq
      exact ⟨out,(forcedClientOrOwner K ho pref hD om tags (full qa) (fourAfterOmit full)).resolve_left out⟩
  have split := Finset.card_sdiff_add_card_inter (near a) A
  change _ + R.card = _ at split
  rw [nearFive] at split
  have three : 3 ≤ R.card := by omega
  have residual {p} (hp : p ∈ D ∩ tagged f c) : (R.erase p).card ≤ 2 := by
    obtain ⟨m,mt,_,X,_,width,_,omits⟩ := taggedUsable K ho pref hD om tags hp
    have am : a ≠ m := fun e => (Finset.mem_sdiff.mp ha).2 (e ▸ mt)
    have covers : ∀ q ∈ D.erase p, q ∈ near m ∨ ∃ w ∈ X, q ∈ near w := by
      intro q hq
      exact (omits q hq).imp_right fun ⟨w,wx,qw,_⟩ => ⟨w,wx,qw⟩
    have ax := forcePencil (a := a) width am covers (fourAfterOmit full)
    let Y := insert m (X.erase a)
    have out : a ∉ Y := by simp [Y,am]
    have small := Finset.card_insert_le m (X.erase a)
    have ec := Finset.card_erase_add_one ax
    have cap : Y.card ≤ 2 := by dsimp [Y]; omega
    have sub : R.erase p ⊆ near a ∩ Y.biUnion near := by
      intro q hq
      obtain ⟨qp,qr⟩ := Finset.mem_erase.mp hq
      obtain ⟨qa,hit⟩ := Finset.mem_inter.mp qr
      refine Finset.mem_inter.mpr ⟨qa,?_⟩
      rcases omits q (Finset.mem_erase.mpr ⟨qp,full qa⟩) with qm | ⟨w,wx,qw,avoid⟩
      · exact Finset.mem_biUnion.mpr ⟨m,Finset.mem_insert_self _ _,qm⟩
      · have wa : w ≠ a := fun e => avoid (e ▸ hit)
        exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨wa,wx⟩),qw⟩
    exact (Finset.card_le_card sub).trans ((pencilMeets out).trans cap)
  have allTags : D ∩ tagged f c ⊆ R := by
    intro p hp
    by_contra out
    have b := residual hp
    rw [Finset.erase_eq_of_notMem out] at b
    omega
  have cnt := tags
  have big := Finset.card_le_card allTags
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (D ∩ tagged f c).card by omega)
  have b := residual hp
  have e := Finset.card_erase_add_one (allTags hp)
  omega

theorem outsidePencilClients (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c a} {D : Finset V} (hD : D ⊆ core K.A K.B c) (om : ∀ p ∈ D, Row K f c D p) (tags : 4 ≤ (D ∩ tagged f c).card) (outside : a ∉ core K.A K.B (!c) \ tagged f (!c))
    {p} (hp : p ∈ D) (need : 4 ≤ (near a ∩ D.erase p).card) :
    a ∈ vertices K.A K.B (f p) := by
  classical
  by_contra miss
  obtain ⟨y,hy,opp⟩ := otherOnOwned ho (hD hp)
  have yc : color y = !c := by revert opp; cases c <;> cases color y <;> decide
  obtain ⟨X,hx,width,_,omits⟩ := om _ hp
  have covers : ∀ q ∈ D.erase p, q ∈ near y ∨ ∃ w ∈ X, q ∈ near w := by
    intro q hq
    rcases omits q hq with all | ⟨w,wx,qw,_⟩
    · exact .inl (near_mem.mpr (all y hy yc).symm)
    · exact .inr ⟨w,wx,qw⟩
  exact outside (hx (forcePencil (a := a) (m := y) width (fun e => miss (e ▸ hy)) covers need))

theorem corePencilsAtMostFour (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (c : Bool) {D : Finset V} (hD : D ⊆ core K.A K.B c) (om : ∀ p ∈ D, Row K f c D p) (tags : 4 ≤ (D ∩ tagged f c).card) (a : V) : (near a ∩ D).card ≤ 4 := by
  classical
  by_contra! large
  have eq : near a ∩ D = near a := Finset.eq_of_subset_of_card_le
    Finset.inter_subset_left (by rw [nearFive]; omega)
  have full : near a ⊆ D := fun q hq => (Finset.mem_inter.mp (eq ▸ hq)).2
  by_cases ha : a ∈ core K.A K.B (!c) \ tagged f (!c)
  · exact noFullCorePencil K ho pref hD om tags ha full
  · have cap := distinctClientWidth K ho (a := a) (F := near a) (c := c)
        (fun q hq => mem_sameColor.mpr (coreMem.mp (hD (full hq))).1)
        (fun q hq => outsidePencilClients K ho pref hD om tags ha (full hq) (fourAfterOmit full))
    rw [nearFive] at cap
    omega

theorem noDisjointFourSecants (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c a b} {D : Finset V} (hD : D ⊆ core K.A K.B c) (om : ∀ p ∈ D, Row K f c D p) (tags : 4 ≤ (D ∩ tagged f c).card)
    (ua : a ∉ tagged f (!c)) (ub : b ∉ tagged f (!c)) (ab : a ≠ b)
    (ac : (near a ∩ D).card = 4) (bc : (near b ∩ D).card = 4)
    (sep : Disjoint (near a ∩ D) (near b ∩ D)) : False := by
  classical
  let T := D ∩ tagged f c
  have tsize : 4 ≤ T.card := tags
  have spec {p : V} (pt : p ∈ T) :
      ∃ m ∈ tagged f (!c), f m = f p ∧
        p ∈ vertices K.A K.B (f a) ∧ p ∈ vertices K.A K.B (f b) ∧
        ∀ q ∈ D.erase p, q ∈ near m ∨
          (q ∉ vertices K.A K.B (f a) ∨ q ∉ vertices K.A K.B (f b)) := by
    obtain ⟨m,mt,mp,X,_,cap,attends,omits⟩ := taggedUsable K ho pref hD om tags pt
    have covers : ∀ q ∈ D.erase p, q ∈ near m ∨ ∃ w ∈ X, q ∈ near w := by
      intro q dq
      exact (omits q dq).imp_right fun ⟨w,wx,qw,_⟩ => ⟨w,wx,qw⟩
    have am : a ≠ m := fun e => ua (e ▸ mt)
    have bm : b ≠ m := fun e => ub (e ▸ mt)
    have ax := forceDisjointFour am bm ac bc sep cap covers
    have bx := forceDisjointFour bm am bc ac sep.symm cap covers
    have eq : ({a,b} : Finset V) = X := Finset.eq_of_subset_of_card_le (Finset.insert_subset ax (Finset.singleton_subset_iff.mpr bx))
      (by simpa [ab] using cap)
    refine ⟨m,mt,mp,attends a ax,attends b bx,?_⟩
    intro q hq
    rcases omits q hq with v | ⟨w,wx,_,avoid⟩
    · exact .inl v
    · rw [← eq] at wx
      simp only [Finset.mem_insert,Finset.mem_singleton] at wx
      rcases wx with rfl | rfl
      · exact .inr (.inl avoid)
      · exact .inr (.inr avoid)
  have dominates {p : V} (pt : p ∈ T) :
      ∃ m, f m = f p ∧ T.erase p ⊆ near m := by
    obtain ⟨m,_,mp,_,_,uses⟩ := spec pt
    refine ⟨m,mp,?_⟩
    intro q hq
    obtain ⟨qp,qt⟩ := Finset.mem_erase.mp hq
    obtain ⟨_,_,_,qa,qb,_⟩ := spec qt
    exact (uses q (Finset.mem_erase.mpr ⟨qp,(Finset.mem_inter.mp qt).1⟩)).resolve_right
      (fun h => h.elim (fun no => no qa) (fun no => no qb))
  obtain ⟨p,hp,q,hq,pq⟩ := Finset.one_lt_card.mp (show 1 < T.card by omega)
  obtain ⟨m,mp,pm⟩ := dominates hp
  obtain ⟨n,nq,qn⟩ := dominates hq
  have cp := mem_sameColor.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hp).2).1
  have cq := mem_sameColor.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hq).2).1
  have mn : m ≠ n := fun e => pq (sameOwnerInjective ho (cp.trans cq.symm)
    (mp.symm.trans ((congrArg f e).trans nq)))
  have sub : (T.erase p).erase q ⊆ near m ∩ near n := by
    intro t ht
    obtain ⟨tq,tm⟩ := Finset.mem_erase.mp ht
    exact Finset.mem_inter.mpr ⟨pm tm,qn (Finset.mem_erase.mpr ⟨tq,(Finset.mem_erase.mp tm).2⟩)⟩
  have small := (Finset.card_le_card sub).trans (commonSmall m n mn)
  have ep := Finset.card_erase_add_one hp
  have eq := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨pq.symm,hq⟩ : q ∈ T.erase p)
  omega

theorem sevenFromBackups (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (c : Bool) {D : Finset V} (hD : D ⊆ core K.A K.B c) (om : ∀ p ∈ D, Row K f c D p) (tags : 4 ≤ (D ∩ tagged f c).card) {X : Finset V}
    (hx : X ⊆ core K.A K.B (!c) \ tagged f (!c)) (width : X.card ≤ 2) :
    (D ∩ X.biUnion near).card ≤ 7 := by
  by_contra! big
  obtain ⟨a,ax,b,bx,ab,ac,bc,sep⟩ := twoFourLines width (by omega : 8 ≤ (D ∩ X.biUnion near).card)
    (fun a _ => corePencilsAtMostFour K ho pref c hD om tags a)
  exact noDisjointFourSecants K ho pref hD om tags (Finset.mem_sdiff.mp (hx ax)).2
    (Finset.mem_sdiff.mp (hx bx)).2 ab ac bc sep

theorem fourSecantOwner (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c a} {D : Finset V} (hD : D ⊆ core K.A K.B c) (om : ∀ p ∈ D, Row K f c D p) (tags : 4 ≤ (D ∩ tagged f c).card) (large : 9 ≤ D.card)
    (sec : (near a ∩ D).card = 4) :
    a ∈ core K.A K.B (!c) \ tagged f (!c) := by
  classical
  by_contra out
  let R := D \ near a
  have cap := distinctClientWidth K ho (a := a) (F := R) (c := c)
    (fun q hq => mem_sameColor.mpr (coreMem.mp (hD (Finset.mem_sdiff.mp hq).1)).1) (by
      intro p hp
      obtain ⟨pd,pa⟩ := Finset.mem_sdiff.mp hp
      apply outsidePencilClients K ho pref hD om tags out pd
      have sub : near a ∩ D ⊆ near a ∩ D.erase p := by
        intro q hq
        obtain ⟨qa,qd⟩ := Finset.mem_inter.mp hq
        exact Finset.mem_inter.mpr ⟨qa,Finset.mem_erase.mpr ⟨fun e => pa (e ▸ qa),qd⟩⟩
      exact sec ▸ Finset.card_le_card sub)
  have cnt := Finset.card_sdiff_add_card_inter D (near a)
  rw [Finset.inter_comm D] at cnt
  change R.card + (near a ∩ D).card = D.card at cnt
  change 9 ≤ D.card at large
  change (near a ∩ D).card = 4 at sec
  omega

theorem nineArbitraryPair (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} {D : Finset V} (hD : D ⊆ core K.A K.B c) (om : ∀ p ∈ D, Row K f c D p) (tags : 4 ≤ (D ∩ tagged f c).card) (large : 9 ≤ D.card)
    {X : Finset V} (cap : X.card ≤ 2) : (D ∩ X.biUnion near).card ≤ 7 := by
  by_contra! eight
  obtain ⟨a,_,b,_,ab,ac,bc,sep⟩ := twoFourLines cap (by omega : 8 ≤ (D ∩ X.biUnion near).card)
    (fun w _ => corePencilsAtMostFour K ho pref c hD om tags w)
  exact noDisjointFourSecants K ho pref hD om tags (Finset.mem_sdiff.mp (fourSecantOwner K ho pref hD om tags large ac)).2
    (Finset.mem_sdiff.mp (fourSecantOwner K ho pref hD om tags large bc)).2 ab ac bc sep

end Cached8101.Restricted
#print axioms Cached8101.Restricted.nineArbitraryPair
