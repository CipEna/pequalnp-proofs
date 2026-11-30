import PEqualNP.Research.L_meta_8101.L_meta_8101_TwelveLabelGeometry
namespace Cached8101.Split
open SixCore (core coreMem taggedInCore)

private theorem oneSurplus {α} [DecidableEq α] (D : Finset α) (n : α → Nat) (pos : ∀ p ∈ D, 1 ≤ n p)
    (limit : ∑ p ∈ D, n p ≤ D.card + 1) {q r} (qd : q ∈ D) (rd : r ∈ D) (q2 : 2 ≤ n q) (r2 : 2 ≤ n r) : q = r := by
  by_contra neq
  let E := D.erase q
  have re : r ∈ E := Finset.mem_erase.mpr ⟨Ne.symm neq,rd⟩
  have sumQ := Finset.sum_erase_add D n qd
  have sumR := Finset.sum_erase_add E n re
  have erQ := Finset.card_erase_add_one qd
  have erR := Finset.card_erase_add_one re
  have floor : (E.erase r).card ≤ ∑ i ∈ E.erase r, n i := by
    simpa using (Finset.sum_le_sum (s := E.erase r) (f := fun _ => 1) (g := n)
      (fun i hi => pos i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2))
  change E.card + 1 = D.card at erQ
  change (∑ i ∈ E, n i) + n q = _ at sumQ
  omega

private theorem heavyPeer (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c s p} (om : Omissions K f (!c)) (hs : s ∈ pencilDestinations K f c) (hp : p ∈ heavy K f c s) :
    ∃ q ∈ clients K f c s, p ≠ q ∧ 2 ≤ (lanes K f c q).card ∧ targets K f c s p ⊆ near q := by
  classical
  obtain ⟨pc,two,big⟩ := Finset.mem_filter.mp hp
  have er := Finset.card_erase_add_one pc
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < ((clients K f c s).erase p).card by omega)
  obtain ⟨qp,qc⟩ := Finset.mem_erase.mp hq
  have dup : 2 ≤ (lanes K f c q).card := by
    by_contra! small
    have cap := targetsThreeOfUniquePeer K ho pref om hs qp.symm pc qc (by omega)
    omega
  refine ⟨q,qc,qp.symm,dup,?_⟩
  intro y hy
  have hit := (Finset.mem_filter.mp hy).2 (Finset.mem_erase.mpr ⟨qp,(Finset.mem_filter.mp qc).2.1⟩)
  exact near_mem.mpr (near_mem.mp hit).symm

private theorem heavyFill (K : Candidate) {f : V → OperandId 20} {c i p q}
    (pens : (near q ∩ core K.A K.B (!c)).card ≤ 4) (hp : p ∈ heavy K f c i)
    (line : targets K f c i p ⊆ near q) :
    4 ≤ (near q ∩ core K.A K.B (!c)).card ∧ near q ∩ core K.A K.B (!c) ⊆ coreClients K f (!c) p := by
  classical
  let R := near q ∩ core K.A K.B (!c)
  let T := targets K f c i p
  have sub : T ⊆ R := fun y hy => Finset.mem_inter.mpr ⟨line hy,(Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1⟩
  have four : 4 ≤ T.card := (Finset.mem_filter.mp hp).2.2
  have cap : R.card ≤ 4 := pens
  have eq : T = R := Finset.eq_of_subset_of_card_le sub (cap.trans four)
  change 4 ≤ R.card ∧ R ⊆ coreClients K f (!c) p
  rw [← eq]
  exact ⟨four,Finset.filter_subset _ _⟩

private theorem bigOwnerNotTagged (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) {c p} (pd : p ∈ core K.A K.B c)
    {R : Finset V} (four : 4 ≤ R.card) (cross : R ⊆ coreClients K f (!c) p) :
    p ∈ extraOwners K f (!(!c)) := by
  rw [Bool.not_not]
  refine Finset.mem_sdiff.mpr ⟨pd,fun tag => ?_⟩
  have b := (Finset.card_le_card cross).trans (tagTargetCap K ho tag)
  omega

private theorem heavyPairEq (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (om : Omissions K f (!c)) (pens : ∀ q, (near q ∩ core K.A K.B (!c)).card ≤ 4)
    (uniq : ∀ q ∈ core K.A K.B c, ∀ r ∈ core K.A K.B c,
      2 ≤ (lanes K f c q).card → 2 ≤ (lanes K f c r).card → q = r)
    {s u p z} (hs : s ∈ pencilDestinations K f c) (hp : p ∈ heavy K f c s)
    (hu : u ∈ pencilDestinations K f c) (hz : z ∈ heavy K f c u) : s = u ∧ p = z := by
  classical
  obtain ⟨q,qc,pq,q2,pLine⟩ := heavyPeer K ho pref om hs hp
  obtain ⟨r,rc,_,r2,zLine⟩ := heavyPeer K ho pref om hu hz
  have qd : q ∈ core K.A K.B c := (Finset.mem_filter.mp qc).1
  have rd : r ∈ core K.A K.B c := (Finset.mem_filter.mp rc).1
  have eq := uniq q qd r rd q2 r2
  have zl : targets K f c u z ⊆ near q := eq ▸ zLine
  obtain ⟨four,xp⟩ := heavyFill K (pens q) hp pLine
  have xz := (heavyFill K (pens q) hz zl).2
  have pc : p ∈ clients K f c s := (Finset.mem_filter.mp hp).1
  have zc : z ∈ clients K f c u := (Finset.mem_filter.mp hz).1
  have pd : p ∈ core K.A K.B c := (Finset.mem_filter.mp pc).1
  have zd : z ∈ core K.A K.B c := (Finset.mem_filter.mp zc).1
  have pz : p = z := by
    by_contra ne
    exact commonFourImpossible K ho om (bigOwnerNotTagged K ho pd four xp)
      (bigOwnerNotTagged K ho zd four xz) ne (by simpa using (coreMem.mp qd).1) four Finset.inter_subset_left xp xz
  have one : (lanes K f c p).card ≤ 1 := by
    by_contra! dup
    exact pq (uniq p pd q qd dup q2)
  have a : s ∈ lanes K f c p := memLanes.mpr ⟨hs,pc⟩
  have b : u ∈ lanes K f c p := memLanes.mpr ⟨hu,pz ▸ zc⟩
  exact ⟨Finset.card_le_one.mp one s a u b,pz⟩

private theorem cardPairsOne {α β : Type} (P : Finset α) (H : α → Finset β)
    (uniq : ∀ s ∈ P, ∀ p ∈ H s, ∀ u ∈ P, ∀ z ∈ H u, s = u ∧ p = z) : (∑ s ∈ P, (H s).card) ≤ 1 := by
  rw [← Finset.card_sigma]
  apply Finset.card_le_one.mpr
  rintro ⟨s,p⟩ hs ⟨u,z⟩ hu
  obtain ⟨sp,ph⟩ := Finset.mem_sigma.mp hs
  obtain ⟨up,zh⟩ := Finset.mem_sigma.mp hu
  obtain ⟨rfl,rfl⟩ := uniq s sp p ph u up z zh
  rfl

theorem heavyCharge (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (om : Omissions K f (!c)) (pens : ∀ q, (near q ∩ core K.A K.B (!c)).card ≤ 4)
    (limit : (∑ s ∈ pencilDestinations K f c, (clients K f c s).card) ≤ (core K.A K.B c).card + 1) :
    (∑ s ∈ pencilDestinations K f c, (heavy K f c s).card) + (core K.A K.B c).card ≤
      ∑ s ∈ pencilDestinations K f c, (clients K f c s).card := by
  classical
  let D := core K.A K.B c
  let P := pencilDestinations K f c
  let H := heavy K f c
  let N := ∑ s ∈ P, (clients K f c s).card
  change N ≤ D.card + 1 at limit
  change (∑ s ∈ P, (H s).card) + D.card ≤ N
  have lower : D.card ≤ N := (Finset.card_le_card (routedCover K ho pref c)).trans Finset.card_biUnion_le
  by_cases le : N ≤ D.card
  · have each (s) (hs : s ∈ P) : H s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨q,qc,_,two,_⟩ := heavyPeer K ho pref om hs hp
      have pd : q ∈ D := (Finset.mem_filter.mp qc).1
      have one := uniqueOfNoSurplus K ho pref le pd
      omega
    have zero : ∑ s ∈ P, (H s).card = 0 := Finset.sum_eq_zero (fun s hs => by rw [each s hs,Finset.card_empty])
    omega
  have nlim := (lanesCount K f c).trans_le limit
  have uniq (q) (qd : q ∈ D) (r) (rd : r ∈ D) (q2 : 2 ≤ (lanes K f c q).card) (r2 : 2 ≤ (lanes K f c r).card) :=
    oneSurplus D (fun x => (lanes K f c x).card) (fun _ h => lanesPos K ho pref h) nlim qd rd q2 r2
  have tie (s) (hs : s ∈ P) (p) (hp : p ∈ H s) (u) (hu : u ∈ P) (z) (hz : z ∈ H u) : s = u ∧ p = z :=
    heavyPairEq K ho pref (s := s) (u := u) (p := p) (z := z) om pens uniq hs hp hu hz
  have one := cardPairsOne P H tie
  omega
end Cached8101.Split
#print axioms Cached8101.Split.heavyCharge
