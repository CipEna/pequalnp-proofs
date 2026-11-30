import PEqualNP.Research.L_meta_8101.L_meta_8101_CorePencilRoutes
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)

theorem dormantOwner (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c} (om : Split.Omissions K f c) (only : OnlyOwned K f c)
    (nine : 9 ≤ (core K.A K.B c).card) (width : (extraOwners K f (!c)).card ≤ 4) :
    ∃ w ∈ extraOwners K f (!c), Split.clients K f c (f w) = ∅ := by
  classical
  let W := extraOwners K f (!c)
  let D := core K.A K.B c
  let T := tagged f c
  let L (w) := Split.clients K f c (f w)
  let n (w) := (coreClients K f c w).card
  let M (w : V) := T ∩ L w
  have t5 : T.card = 5 := (taggedCount ho c).trans five
  have tf : 4 ≤ (tagged f c).card := by change 4 ≤ T.card; omega
  have wc : W.card ≤ 4 := width
  have all : D ⊆ W.biUnion L := ownedCover K ho pref only
  have tcover : T ⊆ W.biUnion M := by
    intro p pt
    obtain ⟨w,wu,cl⟩ := Finset.mem_biUnion.mp (all (taggedInCore ho pref c pt))
    exact Finset.mem_biUnion.mpr ⟨w,wu,Finset.mem_inter.mpr ⟨pt,cl⟩⟩
  obtain ⟨a,aw,heavy⟩ : ∃ w ∈ W, 2 ≤ (M w).card := by
    by_contra! no
    have z := (Finset.card_le_card tcover).trans (Finset.card_biUnion_le_card_mul W M 1 (fun w hw => by have := no w hw; omega))
    omega
  have tiny : n a ≤ 3 := twoTagsSmallOwner K ho heavy
  have maxA : (L a).card ≤ 3 := Split.clientsCapacity K ho c (f a)
  obtain ⟨p,pt,miss⟩ := Finset.exists_mem_notMem_of_card_lt_card (show (L a).card < T.card by omega)
  obtain ⟨b,bw,pm⟩ := Finset.mem_biUnion.mp (tcover pt)
  have bp := Finset.mem_inter.mp pm
  have ba : b ≠ a := fun e => miss (e ▸ bp.2)
  have small : n b ≤ 4 := (activeOwnerClients K ho pref om tf nine bp.2).2 pt
  by_contra! allActive
  have max (w) (wu : w ∈ W) : n w ≤ 5 := by
    obtain ⟨z,cl⟩ := allActive w wu
    exact (activeOwnerClients K ho pref om tf nine cl).1
  have rem := Finset.mem_erase.mpr ⟨ba,bw⟩
  have erA := Finset.card_erase_add_one aw
  have erB := Finset.card_erase_add_one (show b ∈ W.erase a from rem)
  have as := Finset.sum_erase_add W n aw
  have bs := Finset.sum_erase_add (W.erase a) n rem
  have lim := incidenceCap ((W.erase a).erase b) n 5 (fun w hw => max w (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2)
  have rows : (∑ p ∈ D, (backupsOf K f c p).card) = D.card * 2 := by
    calc
      _ = ∑ _p ∈ D, 2 := Finset.sum_congr rfl (fun p hp => Split.nineHasTwoBackups K ho pref om tf hp nine)
      _ = _ := by simp
  have flip := unpairedOverlap K f c D
  change (∑ p ∈ D, (backupsOf K f c p).card) = ∑ w ∈ W, n w at flip
  change 9 ≤ D.card at nine
  omega

private theorem tightDisjoint {α β : Type} [DecidableEq α] [DecidableEq β] (R : Finset α)
    (L : α → Finset β) (tight : (R.biUnion L).card = ∑ w ∈ R, (L w).card) : (R : Set α).PairwiseDisjoint L := by
    let proj (v : Σ _ : α, β) := v.2
    have img : (R.sigma L).image proj = R.biUnion L := by
      ext x
      constructor
      · rintro h
        obtain ⟨⟨w,v⟩,hv,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨wr,cl⟩ := Finset.mem_sigma.mp hv
        exact Finset.mem_biUnion.mpr ⟨w,wr,cl⟩
      · intro h
        obtain ⟨w,wr,cl⟩ := Finset.mem_biUnion.mp h
        exact Finset.mem_image.mpr ⟨⟨w,x⟩,Finset.mem_sigma.mpr ⟨wr,cl⟩,rfl⟩
    have inj : Set.InjOn proj (R.sigma L) := Finset.card_image_iff.mp (by rw [img,Finset.card_sigma]; exact tight)
    intro v vr w wr ne
    apply Finset.disjoint_left.mpr
    intro x xv xw
    have eq := inj (x₁ := ⟨v,x⟩) (Finset.mem_sigma.mpr ⟨vr,xv⟩) (x₂ := ⟨w,x⟩) (Finset.mem_sigma.mpr ⟨wr,xw⟩) rfl
    exact ne (congrArg Sigma.fst eq)

theorem sparseBoundary (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c} (om : Split.Omissions K f c) (only : OnlyOwned K f c)
    (nine : 9 ≤ (core K.A K.B c).card) (opp : (core K.A K.B (!c)).card ≤ 9) :
    (core K.A K.B c).card = 9 ∧ (core K.A K.B (!c)).card = 9 ∧
      ∀ p ∈ core K.A K.B c, (coreClients K f (!c) p).card ≤ 1 := by
  classical
  let D := core K.A K.B c
  let W := extraOwners K f (!c)
  let L (w) := Split.clients K f c (f w)
  let n (w) := (L w).card
  have t := (taggedCount ho (!c)).trans five
  have cnt : W.card + (tagged f (!c)).card = _ := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
  have wc : W.card ≤ 4 := by omega
  obtain ⟨a,aw,empty⟩ := dormantOwner K ho pref five om only nine wc
  let R := W.erase a
  have ra : R.card + 1 = W.card := Finset.card_erase_add_one aw
  have all : D ⊆ R.biUnion L := by
    have orig := ownedCover K ho pref only
    change D ⊆ W.biUnion L at orig
    have eq : W.biUnion L = L a ∪ R.biUnion L := by conv_lhs => rw [← Finset.insert_erase (show a ∈ W from aw),Finset.biUnion_insert]
    simpa only [eq,show L a = ∅ from empty,Finset.empty_union] using orig
  have load := (Finset.card_le_card all).trans Finset.card_biUnion_le
  change D.card ≤ ∑ w ∈ R, n w at load
  have cap (w) (_ : w ∈ R) : n w ≤ 3 := Split.clientsCapacity K ho c (f w)
  have lim := incidenceCap R n 3 cap
  change 9 ≤ D.card at nine
  refine ⟨by change D.card = 9; omega,by omega,?_⟩
  have full (w) (wr : w ∈ R) : n w = 3 := by
    have z := individualFloor cap load wr
    have mx := cap w wr
    omega
  have dis : (R : Set V).PairwiseDisjoint L := by
    apply tightDisjoint
    have le := Finset.card_le_card all
    have up := Finset.card_biUnion_le (s := R) (t := L)
    change (R.biUnion L).card ≤ ∑ w ∈ R, n w at up
    change (R.biUnion L).card = ∑ w ∈ R, n w
    omega
  intro p pd
  obtain ⟨w,wr,cl⟩ := Finset.mem_biUnion.mp (all pd)
  have inc : L w ⊆ sector K c (f w) := fun x hx => (Finset.mem_filter.mp hx).2.1
  have big := (full w wr).symm.trans_le (Finset.card_le_card inc)
  have er := Finset.card_erase_add_one (inc cl)
  have sub : coreClients K f (!c) p ⊆ Split.targets K f c (f w) p := by
    intro y hy
    obtain ⟨yd,hit⟩ := Finset.mem_filter.mp hy
    obtain ⟨v,vw,cl',loc⟩ := ownedWitness K ho pref only pd (coreMem.mp yd).1 hit
    have vr : v ∈ R := Finset.mem_erase.mpr ⟨fun e => Finset.notMem_empty p (empty ▸ (show p ∈ Split.clients K f c (f a) from e ▸ cl')),vw⟩
    have eq : v = w := by
      by_contra ne
      exact Finset.disjoint_left.mp (dis vr wr ne) cl' cl
    exact Finset.mem_filter.mpr ⟨hy,eq ▸ loc⟩
  exact (Finset.card_le_card sub).trans (Split.targetsSmall K f c (f w) p (by omega))

end Cached8101.Restricted
#print axioms Cached8101.Restricted.sparseBoundary
