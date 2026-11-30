import PEqualNP.Research.L_meta_8101.L_meta_8101_NineSharedGeometry
namespace Cached8101.Split
open SixCore (core coreMem taggedInCore)

noncomputable def tagClients (K : Candidate) (f : V → OperandId 20) (c : Bool) (s : OperandId 20) : Finset V :=
  clients K f c s ∩ tagged f c

noncomputable def heavy (K : Candidate) (f : V → OperandId 20) (c : Bool) (s : OperandId 20) :=
  (clients K f c s).filter fun p => (clients K f c s).card = 2 ∧ 4 ≤ (targets K f c s p).card

theorem tagIncidences (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c : Bool) :
    (paired f).card ≤ ∑ s ∈ pencilDestinations K f c, (tagClients K f c s).card := by
  have found (p : V) (pt : p ∈ tagged f c) : ∃ s ∈ pencilDestinations K f c, p ∈ tagClients K f c s := by
    have nz : (lanes K f c p).Nonempty := Finset.card_pos.mp (lanesPos K ho pref (p := p) (c := c) (taggedInCore ho pref c pt))
    let s := nz.choose
    have sh : s ∈ pencilDestinations K f c ∧ p ∈ clients K f c s := (memLanes (K := K) (f := f) (c := c) (p := p) (s := s)).mp nz.choose_spec
    have tc : p ∈ tagClients K f c s := Finset.mem_inter.mpr ⟨sh.2,pt⟩
    exact ⟨s,sh.1,tc⟩
  have sub := coverByMembership (T := tagged f c) (U := pencilDestinations K f c) (L := tagClients K f c) found
  exact (taggedCount ho c).symm.trans_le ((Finset.card_le_card sub).trans Finset.card_biUnion_le)

theorem ownedTriplesOneTag (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (om : Omissions K f (!c)) (tags : 4 ≤ (tagged f (!c)).card) (nine : 9 ≤ (core K.A K.B (!c)).card)
    {s} (owned : s ∈ unpairedCoreSigns K f c) (three : 3 ≤ (clients K f c s).card) :
    (tagClients K f c s).card ≤ 1 := by
  classical
  obtain ⟨w,wu,ws⟩ := Finset.mem_image.mp owned
  obtain ⟨q,_,line⟩ := nineOwnedPencil K ho pref om tags (Finset.mem_sdiff.mp wu).1 nine
  let S := sector K c s
  have loc : S ⊆ near q := by
    intro p hp
    obtain ⟨ps,pc⟩ := Finset.mem_inter.mp hp
    exact near_mem.mpr (line p (ws ▸ ps) (by simpa using mem_sameColor.mp pc))
  have inc : clients K f c s ⊆ S := fun p hp => (Finset.mem_filter.mp hp).2.1
  have n := Finset.card_le_card inc
  have eq (p) (hp : p ∈ tagClients K f c s) : f p = f q := by
    obtain ⟨cl,pt⟩ := Finset.mem_inter.mp hp
    obtain ⟨y,yc,hit,nearY⟩ := (Finset.mem_filter.mp cl).2.2
    obtain ⟨m,_,mp,shape⟩ := tagPartner ho pt
    rw [shape,Finset.mem_insert,Finset.mem_singleton] at hit
    have pc := mem_sameColor.mp (Finset.mem_filter.mp pt).1
    have ym := hit.resolve_left (fun e => negFlip c (yc.symm.trans ((congrArg color e).trans pc)))
    have yq : y = q := by
      by_contra neq
      have sub : S.erase p ⊆ near y ∩ near q := fun z hz => Finset.mem_inter.mpr ⟨nearY hz,loc (Finset.mem_erase.mp hz).2⟩
      have b := (Finset.card_le_card sub).trans (commonSmall y q neq)
      have er := Finset.card_erase_add_one (inc cl)
      omega
    exact mp.symm.trans (congrArg f (ym.symm.trans yq))
  apply Finset.card_le_one.mpr
  intro p hp r hr
  have col (x) (hx : x ∈ tagClients K f c s) := mem_sameColor.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).1
  exact sameOwnerInjective ho ((col p hp).trans (col r hr).symm) ((eq p hp).trans (eq r hr).symm)

theorem oneOutsideOwned (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (c : Bool) (large : 12 ≤ (core K.A K.B c).card) :
    (pencilDestinations K f c \ unpairedCoreSigns K f c).card ≤ 1 := by
  classical
  let F := freeFor K f c
  have fw : F.card ≤ 2 := fiveFreeWidth K ho pref five c
  obtain ⟨s,sf,no⟩ : ∃ s ∈ F, ¬inOnePencilWithException K c s := by
    by_contra! all
    have b := (Finset.card_le_card (coreInFree K ho c)).trans (pencilUnionSize K c F all)
    omega
  have sub : pencilDestinations K f c \ unpairedCoreSigns K f c ⊆ F.erase s := by
    intro j hj
    obtain ⟨jp,ju⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨dst,can⟩ := Finset.mem_filter.mp jp
    exact Finset.mem_erase.mpr ⟨fun e => no (e ▸ can),(Finset.mem_union.mp dst).resolve_right ju⟩
  have le := Finset.card_le_card sub
  have er := Finset.card_erase_add_one sf
  omega
end Cached8101.Split
#print axioms Cached8101.Split.ownedTriplesOneTag
