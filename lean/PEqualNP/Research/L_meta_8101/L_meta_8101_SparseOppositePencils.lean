import PEqualNP.Research.L_meta_8101.L_meta_8101_SparseActivity
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
open Split (clients targets lanes memLanes)

theorem eightPositive (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c} (om : Split.Omissions K f (!c)) (nine : (core K.A K.B (!c)).card = 9) :
    8 ≤ ((core K.A K.B c).filter (fun p => 0 < (coreClients K f (!c) p).card)).card := by
  classical
  let D := core K.A K.B c
  let T := tagged f c
  let n (p) := (coreClients K f (!c) p).card
  let G := D.filter fun p => 0 < n p
  have tn : T.card = 5 := (taggedCount ho c).trans five
  have ot := (taggedCount ho (!c)).trans five
  have need := Split.demandLower K ho pref (!c) 2 (fun _ hp =>
    (Split.nineHasTwoBackups K ho pref om (by omega) hp nine.ge).ge)
  simp only [Bool.not_not,five,nine] at need
  have tg : T ⊆ G := by
    intro p pt
    obtain ⟨m,mc,mp,_⟩ := tagPartner ho pt
    have mt : m ∈ tagged f (!c) := Finset.mem_filter.mpr ⟨mem_sameColor.mpr mc,mp ▸ (Finset.mem_filter.mp pt).2⟩
    have ma : m ∈ coreClients K f (!c) p := Finset.mem_filter.mpr ⟨taggedInCore ho pref (!c) mt,mp ▸ (ho m).1⟩
    exact Finset.mem_filter.mpr ⟨taggedInCore ho pref c pt,Finset.card_pos.mpr ⟨m,ma⟩⟩
  have cap (p) (pu : p ∈ G \ T) : n p ≤ 7 := by
    obtain ⟨pg,pt⟩ := Finset.mem_sdiff.mp pu
    have pd := (Finset.mem_filter.mp pg).1
    exact Split.sevenClientCap K ho pref om (by omega) (by
      simp only [Bool.not_not]; exact Finset.mem_sdiff.mpr ⟨pd,pt⟩) nine.ge
  have sum : (∑ p ∈ G, n p) = ∑ p ∈ D, n p := by
    exact Finset.sum_filter_of_ne (fun p _ ne => Nat.pos_of_ne_zero ne)
  have tag := incidenceCap T n 1 (fun p pt => Split.tagTargetCap K ho pt)
  have un := incidenceCap (G \ T) n 7 cap
  have split := Finset.sum_sdiff tg (f := n)
  have ec := Finset.card_sdiff_add_card_eq_card tg
  change 5+9*2 ≤ ∑ p ∈ D, n p at need
  change 8 ≤ G.card
  omega

attribute [local irreducible] core near vertices

theorem escapeOutsidePencil (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c s q} (qout : q ∉ core K.A K.B (!c)) (line : sector K c s ⊆ near q) (size : 3 ≤ (sector K c s).card)
    {p} (pd : p ∈ core K.A K.B c) (pos : (coreClients K f (!c) p).Nonempty) :
    p ∈ ((freeFor K f c).erase s ∪ unpairedCoreSigns K f c).biUnion (clients K f c) := by
  classical
  obtain ⟨y,hy⟩ := pos
  obtain ⟨yd,hit⟩ : y ∈ core K.A K.B (!c) ∧ y ∈ vertices K.A K.B (f p) := Finset.mem_filter.mp hy
  have yc := (coreMem.mp yd).1
  obtain ⟨t,tp,pt,loc⟩ := localizedOwnerDestination K ho pref (p := p) (c := c) (y := y) (coreMem.mp pd).1 yc hit
  have client : p ∈ clients K f c t := Finset.mem_filter.mpr ⟨pd,pt,y,yc,hit,loc⟩
  have ne : t ≠ s := by
    rintro rfl
    have diff : y ≠ q := fun e => qout (e ▸ yd)
    have sub : (sector K c t).erase p ⊆ near y ∩ near q := fun z hz => Finset.mem_inter.mpr ⟨loc hz,line (Finset.mem_erase.mp hz).2⟩
    have b := (Finset.card_le_card sub).trans (commonSmall y q diff)
    have z := Finset.card_erase_add_one pt
    omega
  refine Finset.mem_biUnion.mpr ⟨t,?_,client⟩
  exact (Finset.mem_union.mp (Finset.mem_filter.mp tp).1).elim (fun tf => Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,tf⟩)) (Finset.mem_union_right _)


theorem noSparseNine (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c} (om : Split.Omissions K f (!c)) (nine : (core K.A K.B (!c)).card = 9)
    (big : (core K.A K.B c).card = 9)
    (thin : ∀ p ∈ core K.A K.B (!c), (coreClients K f (!(!c)) p).card ≤ 1) : False := by
  classical
  let D := core K.A K.B c
  let F := freeFor K f c
  let U := unpairedCoreSigns K f c
  let L := clients K f c
  let n (s) := (L s).card
  have size : D.card = 9 := big
  have ot := (taggedCount ho (!c)).trans five
  have rem := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
  have uc : U.card ≤ 4 := Finset.card_image_le.trans (by omega)
  have fc : F.card ≤ 2 := fiveFreeWidth K ho pref five c
  have bound (s) (su : s ∈ U) : n s ≤ 1 := by
    obtain ⟨w,wu,rfl⟩ := Finset.mem_image.mp su
    have sub : L (f w) ⊆ coreClients K f c w := fun p hp => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hp).1,(Finset.mem_inter.mp (Finset.mem_filter.mp hp).2.1).1⟩
    exact (Finset.card_le_card sub).trans (by simpa only [Bool.not_not] using thin w (Finset.mem_sdiff.mp wu).1)
  have ds : pencilDestinations K f c ⊆ F ∪ U := Finset.filter_subset _ _
  have cover := (liftedDemand K ho pref c ds).1
  rw [Finset.sum_union (freeOwnedDisjoint K f c)] at cover
  change D.card ≤ (∑ s ∈ F, n s) + ∑ s ∈ U, n s at cover
  have ub := incidenceCap U n 1 bound
  have freeLoad : 5 ≤ ∑ s ∈ F, n s := by omega
  have three (s) (_ : s ∈ F) : n s ≤ 3 := Split.clientsCapacity K ho c s
  have all (s) (sf : s ∈ F) : 2 ≤ n s := by
    have z := individualFloor three freeLoad sf
    omega
  obtain ⟨s,sf,triple⟩ : ∃ s ∈ F, 3 ≤ n s := by
    by_contra! small
    have z := incidenceCap F n 2 (fun j hj => by have := small j hj; omega)
    omega
  have fiveSector (j) (jf : j ∈ F) : (sector K c j).card ≤ 5 := by
    rcases Split.twoClientShape K f c j (all j jf) with b | ⟨y,_,line⟩
    · omega
    · exact (Finset.card_le_card line).trans_eq (nearFive _)
  have er := Finset.card_erase_add_one sf
  have col := Finset.card_biUnion_le_card_mul (F.erase s) (sector K c) 5 (fun j hj => fiveSector j (Finset.mem_erase.mp hj).2)
  have sc := Finset.card_le_card (coreInFree K ho c)
  change D.card ≤ (F.biUnion (sector K c)).card at sc
  have eq : F.biUnion (sector K c) = sector K c s ∪ (F.erase s).biUnion (sector K c) := by
    conv_lhs => rw [← Finset.insert_erase sf,Finset.biUnion_insert]
  rw [eq] at sc
  have cl := sc.trans (Finset.card_union_le _ _)
  obtain ⟨q,_,line⟩ := (Split.twoClientShape K f c s (all s sf)).resolve_left (by omega)
  have qout : q ∉ core K.A K.B (!c) := by
    intro qd
    have b := twoOnCorePencil K ho pref om (by omega) nine.ge qd line
    change n s ≤ 2 at b
    omega
  let G := D.filter fun p => 0 < (coreClients K f (!c) p).card
  have good : G ⊆ (F.erase s ∪ U).biUnion L := by
    intro p pg
    have hh := Finset.mem_filter.mp (show p ∈ D.filter (fun v => 0 < (coreClients K f (!c) v).card) from pg)
    have wide : 3 ≤ (sector K c s).card := by omega
    exact escapeOutsidePencil K ho pref (c := c) (q := q) (s := s) (p := p) qout line wide hh.1 (Finset.card_pos.mp hh.2)
  have lo : 8 ≤ G.card := eightPositive K ho pref five (c := c) om nine
  have limit := (Finset.card_le_card good).trans Finset.card_biUnion_le
  have dis : Disjoint (F.erase s) U := (freeOwnedDisjoint K f c).mono_left (Finset.erase_subset _ _)
  rw [Finset.sum_union dis] at limit
  change G.card ≤ (∑ j ∈ F.erase s, n j) + ∑ j ∈ U, n j at limit
  have z := incidenceCap (F.erase s) n 3 (fun j _ => Split.clientsCapacity K ho c j)
  omega

theorem noOwnedOnlyLarge (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c} (om : Split.Omissions K f c) (only : OnlyOwned K f c)
    (nine : 9 ≤ (core K.A K.B c).card) (opp : (core K.A K.B (!c)).card ≤ 9) : False := by
  obtain ⟨a,b,thin⟩ := sparseBoundary K ho pref five om only nine opp
  apply noSparseNine K ho pref five (c := !c) (by simpa only [Bool.not_not] using om) (by simpa only [Bool.not_not] using a) b
  simpa only [Bool.not_not] using thin
end Cached8101.Restricted
#print axioms Cached8101.Restricted.noOwnedOnlyLarge
